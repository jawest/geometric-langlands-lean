import GLCSpectralWeightEvaluation

/-! # Compactness forces compact components and finite support in the localization -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

/-- Support uses the categorical zero condition after localization. -/
def support (X : ℤ → C) : Set ℤ := {i | ¬IsZero (X i)}

theorem strict_presentation (X : Derived k) :
    ∃ A : Family k, X = (localize k).obj A := by
  refine ⟨fun d => (Localization.Construction.objEquiv (qis k)).symm (X d),?_⟩
  funext d
  exact ((Localization.Construction.objEquiv (qis k)).apply_symm_apply (X d)).symm

variable (A : Family k)

def toSlice (d : ℤ) : (localize k).obj A ⟶ fibre A d :=
  intoAt d (fun _ => off d (A d)) (centre A d).inv

theorem slice_retract (d : ℤ) : includeAt A d ≫ toSlice A d = 𝟙 _ := by
  apply ext_at d (fun _ => off d (A d))
  change ((slices A).inj d d) ≫ intoAt (X := (localize k).obj A) d
    (fun _ => off d (A d)) (centre A d).inv d = 𝟙 _
  rw [centre_inj,intoAt_self]
  exact (centre A d).hom_inv_id

theorem compact_component.{s} (X : Derived k) (h : Compact.{_,_,s} X) (d : ℤ) :
    Compact.{_,_,s} (X d) := by
  obtain ⟨B,rfl⟩ := strict_presentation X
  have hc := compact_retract _ _ (slice_retract B d) h
  have he := reflect_component (empty_zero k) d (fun _ => off d (B d)) hc
  rw [at_weight] at he
  exact he

/-- At an omitted weight every leg of the proposed intermediate coproduct
has zero source. Evaluation makes any two maps out of that fibre equal
after precomposition with the comparison. -/
theorem omitted_zero {J : Type r} (p : J → ℤ) (b : Cofan (fun i => fibre A (p i)))
    (hb : IsColimit b) (g : (localize k).obj A ⟶ b.pt) (j : b.pt ⟶ (localize k).obj A)
    (e : g ≫ j = 𝟙 _) (d : ℤ) (hd : ∀ i, d ≠ p i) :
    IsZero ((localize k).obj A d) := by
  let z := (qis k).Q.map (dgZero k (A d) (A d))
  have hj : j d ≫ z = j d := by
    apply Cofan.IsColimit.hom_ext (componentColimit (empty_zero k) hb d)
    intro i
    exact (off (p i) (A (p i)) (hd i)).eq_of_src _ _
  have hg : g d ≫ j d = 𝟙 ((localize k).obj A d) := congrFun e d
  apply (localized_zero_iff (qis k) (qis k).Q (A d)).mpr
  rw [(qis k).Q.map_id]
  change 𝟙 ((localize k).obj A d) = z
  exact hg.symm.trans ((congrArg (fun t => g d ≫ t) hj.symm).trans
    (by rw [← Category.assoc,hg,Category.id_comp]))

theorem support_bound.{s} (h : FiniteThrough (lifted.{_,_,s} (slices A)) (𝟙 _)) :
    (support ((localize k).obj A)).Finite := by
  obtain ⟨S,b,⟨hb⟩,g,j,_,e⟩ := h
  refine (S.image ULift.down).finite_toSet.subset ?_
  intro d hd
  by_contra hn
  apply hd
  exact omitted_zero A (fun i : S => i.val.down) b hb g j e d
    (fun i hdi => hn (Finset.mem_image.mpr ⟨i.val,i.property,hdi.symm⟩))

theorem compact_support.{s} (X : Derived k) (h : Compact.{_,_,s} X) :
    (support X).Finite := by
  obtain ⟨B,rfl⟩ := strict_presentation X
  exact support_bound B (h _ _ _ (liftColimit _ (slicesColimit B)) (𝟙 _))

end
end GLCSpectral.Weight
