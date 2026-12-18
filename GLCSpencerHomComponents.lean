import GLCSpencerHomLocal

/-! The two terms used locally exhaust Mathlib's Hom cochains. The common [2] shift of both windows cancels in Hom. -/

namespace GLCSpencer.Compare
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open scoped ZeroObject
variable {R : Type u} [Ring R] (M : Type u) [AddCommGroup M] [Module R M] (D : R)

theorem off_ideal : ∀ (q : ℤ), q ≠ 1 → IsZero ((idealWindow M R).X q)
  | .ofNat 0, _ => isZero_zero _
  | .ofNat 1, h => (h rfl).elim
  | .ofNat 2, _ => isZero_zero _
  | .ofNat (_+3), _ => isZero_zero _
  | .negSucc _, _ => isZero_zero _

theorem off_free : ∀ (p : ℤ), p ≠ 1 → p ≠ 2 → IsZero ((freeWindow D).X p)
  | .ofNat 0, _, _ => isZero_zero _
  | .ofNat 1, h, _ => (h rfl).elim
  | .ofNat 2, _, h => (h rfl).elim
  | .ofNat (_+3), _, _ => isZero_zero _
  | .negSucc _, _, _ => isZero_zero _

theorem off_hom (n : ℤ) (h : n ≠ -1) (g : n ≠ 0)
    (z : Cochain (freeWindow D) (idealWindow M R) n) : z = 0 := by
  apply Cochain.ext
  intro p q hpq
  by_cases e : q = 1
  · exact (off_free D p (by omega) (by omega)).eq_of_src _ _
  exact (off_ideal M q e).eq_of_tgt _ _

def component (p n : ℤ) (h : p + n = 1) :
    Cochain (freeWindow D) (idealWindow M R) n ≃+
      ((freeWindow D).X p ⟶ (idealWindow M R).X 1) where
  toFun z := z.v p 1 h
  invFun f := Cochain.mk fun i j hij =>
    if hj : j = 1 then by
      have hi : i = p := by omega
      subst i j
      exact f
    else 0
  left_inv z := by
    apply Cochain.ext
    intro i j hij
    by_cases e : j = 1
    · have a : i = p := by omega
      subst i j
      rw [Cochain.mk_v,dif_pos rfl]
    exact (off_ideal M j e).eq_of_tgt _ _
  right_inv f := by simp
  map_add' _ _ := rfl

def unbundle : (ModuleCat.of R R ⟶ ModuleCat.of R M) ≃+ (R →ₗ[R] M) where
  toFun f := f.hom
  invFun f := ModuleCat.ofHom f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def onFirst : Cochain (freeWindow D) (idealWindow M R) 0 ≃+ (R →ₗ[R] M) :=
  (component M D 1 0 rfl).trans (unbundle M)

def onZero : Cochain (freeWindow D) (idealWindow M R) (-1) ≃+ (R →ₗ[R] M) :=
  (component M D 2 (-1) rfl).trans (unbundle M)

theorem component_d (k : Type u) [Field k] [Module k M] [SMulCommClass R k M]
    (z : Cochain (freeWindow D) (idealWindow M R) (-1)) :
    onFirst M D (δ (-1) 0 z) =
    pre k M D (onZero M D z) := by
  exact congrArg ModuleCat.Hom.hom (hom_sign M D z)

end
end GLCSpencer.Compare
