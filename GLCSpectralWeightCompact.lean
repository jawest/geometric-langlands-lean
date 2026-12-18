import GLCSpectralShiftAlias
import GLCSpectralWeightCofan

/-! # A single free fibre is compact for arbitrary coproducts of the given size -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

variable {J : Type u}

theorem present (F : J → Derived k) :
    ∃ G : J → Family k, F = fun i => (localize k).obj (G i) := by
  refine ⟨fun i d => (Localization.Construction.objEquiv (qis k)).symm (F i d),?_⟩
  funext i d
  exact ((Localization.Construction.objEquiv (qis k)).apply_symm_apply (F i d)).symm

variable [DecidableEq J] (G : J → Family k)

def sumCofan : Cofan (fun i => (localize k).obj (G i)) :=
  Cofan.mk ((localize k).obj (fun d => dgSum (fun i => G i d)))
    (fun i d => (qis k).Q.map (dgIn (fun j => G j d) i))

def sumColimit : IsColimit (sumCofan G) :=
  pointwise _ (fun d => localizedSum (qis k).Q (fun i => G i d))

def sumLeg (S : Finset J) :
    (sumCofan (fun i : S => G i.val)).pt ⟶ (sumCofan G).pt :=
  fun d => (qis k).Q.map (finiteIn (fun i => G i d) S)

theorem sumLeg_fac (S : Finset J) (i : S) :
    (sumCofan (fun j : S => G j.val)).inj i ≫ sumLeg G S = (sumCofan G).inj i.val :=
  funext fun d => ((qis k).Q.map_comp _ _).symm.trans
    (congrArg (qis k).Q.map (finiteIn_fac (fun j => G j d) S i))

theorem free_factor_at (a n : ℤ) (f : (localize k).obj (single a (freeAt n k)) ⟶
    (sumCofan G).pt) : FiniteThrough (sumCofan G) f := by
  let e := eqToIso (at_weight a (freeAt n k))
  obtain ⟨S,g,hg⟩ := shifted_factor n (qis k).Q (fun i => G i a) (e.inv ≫ f a)
  let b := sumCofan (fun i : S => G i.val)
  refine ⟨S,b,⟨sumColimit _⟩,extendAt (Y := b.pt) a (fun _ => off a _) (e.hom ≫ g),
    sumLeg G S,sumLeg_fac G S,?_⟩
  apply ext_at a (fun _ => off a _)
  rw [Pi.comp_apply,extendAt_self,Category.assoc]
  exact (congrArg (fun t => e.hom ≫ t) hg).trans (e.hom_inv_id_assoc _)

theorem single_shifted (k : Type u) [Field k] (a n : ℤ) :
    Compact.{_,_,u} ((localize k).obj (single a (freeAt n k))) := by
  classical
  intro J F
  obtain ⟨H,rfl⟩ := present F
  intro c hc f
  exact via_chosen (sumColimit H) hc f (free_factor_at H a n)

theorem shift_zero (k : Type u) [Field k] : freeAt 0 k = regular k := by
  simp [freeAt,translatedDG,sign]

theorem single_free (k : Type u) [Field k] (a : ℤ) :
    Compact.{_,_,u} ((localize k).obj (single a (regular k))) :=
  shift_zero k ▸ single_shifted k a 0

end
end GLCSpectral.Weight
