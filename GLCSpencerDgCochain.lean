import GLCSpencerTwoMaps

/-! Cochains on the actual rank-two Spencer resolution. Both terms are displayed before the common even shift by two. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open GLC1.ProjectiveLine Cartier.Augmentation
open scoped ZeroObject
variable (k : Type u) [Field k] {R : Type u} [Ring R] [Algebra k R] (D : R)

abbrev End (n : ℤ) := Cochain (Two.resolution k D) (Two.resolution k D) n

theorem off : ∀ (p : ℤ), p ≠ 1 → p ≠ 2 → IsZero ((Two.resolution k D).X p)
  | .ofNat 0, _, _ => isZero_zero _
  | .ofNat 1, h, _ => (h rfl).elim
  | .ofNat 2, _, h => (h rfl).elim
  | .ofNat (_+3), _, _ => isZero_zero _
  | .negSucc _, _, _ => isZero_zero _

theorem ext0 {a b : End k D 0}
    (p : a.v 1 1 rfl = b.v 1 1 rfl) (q : a.v 2 2 rfl = b.v 2 2 rfl) : a = b := by
  apply Cochain.ext₀
  intro i
  by_cases hi : i = 1
  · subst i; exact p
  by_cases hj : i = 2
  · subst i; exact q
  exact (off k D i hi hj).eq_of_src _ _

theorem ext1 {a b : End k D 1} (p : a.v 1 2 rfl = b.v 1 2 rfl) : a = b := by
  apply Cochain.ext
  intro i j h
  by_cases hi : i = 1
  · have hj : j = 2 := by omega
    subst i j
    exact p
  by_cases hj : i = 2
  · exact (off k D j (by omega) (by omega)).eq_of_tgt _ _
  exact (off k D i hi hj).eq_of_src _ _

theorem high (a : End k D 2) : a = 0 := by
  apply Cochain.ext
  intro i j h
  by_cases hi : i = 1 ∨ i = 2
  · exact (off k D j (by omega) (by omega)).eq_of_tgt _ _
  exact (off k D i (by omega) (by omega)).eq_of_src _ _

def diag (f : Two.Hom k R R) : End k D 0 :=
  Cochain.ofHoms fun i => match i with
    | .ofNat 1 => ModuleCat.ofHom f
    | .ofNat 2 => ModuleCat.ofHom f
    | _ => 0

def up (f : Two.Hom k R R) : End k D 1 :=
  Cochain.mk fun i j h =>
    if hi : i = 1 then by
      have hj : j = 2 := by omega
      subst i j
      exact ModuleCat.ofHom f
    else 0

theorem differential (f : Two.Hom k R R) :
    δ 0 1 (diag k D f) =
      up k D ((Two.twice k (rightD D)).comp f - f.comp (Two.twice k (rightD D))) := by
  apply ext1
  rw [δ_v 0 1 rfl _ 1 2 rfl 1 2 rfl rfl,
    show (Two.resolution k D).d 1 2 = ModuleCat.ofHom (Two.twice k (rightD D))
      from CochainComplex.of_d _ _ (Cartier.Augmentation.square _) 1,
    Int.negOnePow_one,Units.neg_smul,one_smul,← sub_eq_add_neg]
  rfl

end
end GLCSpencer.LocalDg
