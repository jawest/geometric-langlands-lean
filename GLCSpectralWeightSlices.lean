import GLCSpectralWeightWitness

/-! # The actual coproduct over weights and its infinite-support identity -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

variable (X : Family k)

abbrev fibre (i : ℤ) := (localize k).obj (single i (X i))
abbrev centre (i : ℤ) : fibre X i i ≅ (localize k).obj X i :=
  eqToIso (at_weight i (X i))

def includeAt (i : ℤ) : fibre X i ⟶ (localize k).obj X :=
  extendAt i (fun _ => off i (X i)) (centre X i).hom

def slices : Cofan (fibre X) :=
  Cofan.mk ((localize k).obj X) (includeAt X)

theorem centre_inj (i : ℤ) : (slices X).inj i i = (centre X i).hom :=
  extendAt_self (Y := (localize k).obj X) i _ _

def slicesColimit : IsColimit (slices X) := by
  refine mkCofanColimit _ (fun t d => (centre X d).inv ≫ t.inj d d) ?_ ?_
  · intro t i
    apply ext_at i (fun _ => off i (X i))
    rw [Pi.comp_apply,centre_inj]
    exact (centre X i).hom_inv_id_assoc _
  · intro t m hm
    funext d
    have e := congrFun (hm d) d
    rw [Pi.comp_apply,centre_inj] at e
    exact ((centre X d).inv_hom_id_assoc (m d)).symm.trans
      (congrArg (fun t => (centre X d).inv ≫ t) e)

theorem identity_obstruction (hne : ∀ i, ¬IsZero ((localize k).obj X i)) :
    Obstruction (slices X) (𝟙 _) := by
  intro S
  obtain ⟨d,hd⟩ := missing S
  let q := (qis k).Q.map (dgZero k (X d) (X d))
  refine ⟨(localize k).obj X,𝟙 _,atEnd ((localize k).obj X) d q,?_,?_⟩
  · intro i hi
    apply ext_at i (fun _ => off i (X i))
    rw [Pi.comp_apply,Pi.comp_apply,atEnd_off _ _ _ (show i ≠ d from fun e => hd (e ▸ hi))]
    rfl
  · intro he
    apply hne d
    apply (localized_zero_iff (qis k) (qis k).Q (X d)).mpr
    rw [(qis k).Q.map_id]
    rw [Category.id_comp,Category.id_comp] at he
    exact (congrFun he d).trans (atEnd_self _ _ _)

theorem no_finite_slices (hne : ∀ i, ¬IsZero ((localize k).obj X i)) :
    ¬FiniteThrough (slices X) (𝟙 _) := separates (identity_obstruction X hne)

theorem everywhere (A : DG k) (hne : ¬IsZero ((qis k).Q.obj A)) :
    ¬Compact.{_,_,u} ((localize k).obj (fun _ => A)) :=
  obstruction _ (slicesColimit (fun _ => A)) (𝟙 _) (identity_obstruction _ (fun _ => hne))

theorem distinct (a : ℤ) (A B : DG k) (hne : ¬IsZero ((qis k).Q.obj A)) :
    ¬Nonempty ((localize k).obj (fun _ => A) ≅ (localize k).obj (single a B)) := by
  rintro ⟨e⟩
  exact hne ((off a B (d := a+1) (by omega)).of_iso
    ((Pi.eval (fun _ : ℤ => (qis k).Localization) (a+1)).mapIso e))

end
end GLCSpectral.Weight
