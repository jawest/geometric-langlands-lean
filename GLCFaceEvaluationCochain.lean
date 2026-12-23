import GLCFaceEvaluationLocalChain
import GLCFaceGeneratorCalculus

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct BigOperators
namespace GLCFaceEvaluationCochain
open GLCSimplexFaces GLCFaceResolution GLCFaceGeneratorCalculus
open GLCFaceEvaluationRoute GLCFaceCoordinateEvaluation GLCFaceEvaluationLocalChain
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable (X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up) (S : Fits X K)
variable (i : Faces)

theorem interior_move (p q n : ℕ) (h : p+q+1=n) :
    evaluateCoordinate X K S.identify (p+1) q n (by omega) i ≫ (X.obj i).d q (q+1) =
      (((K.total up).d n (n+1) ▷ ((chains A).obj i).X (p+1)) ≫
        evaluateCoordinate X K S.identify (p+1) (q+1) (n+1) (by omega) i) +
      (n : ℤ).negOnePow •
        (((K.total up).X n ◁ ((chains A).obj i).d (p+1) p) ≫
          evaluateCoordinate X K S.identify p (q+1) n (by omega) i) := by
  refine ext_on_generator (A := A) (P := (show Type from level (p+1) ⟶ i))
    (U := (K.total up).X n) (V := (X.obj i).X (q+1)) _ _ ?_
  intro t α
  change (X.obj i).d q (q+1) (evaluateCoordinate X K S.identify (p+1) q n (by omega) i
    (t ⊗ₜ[A] Finsupp.single α (1 : A))) = _
  simp only [ModuleCat.hom_add, LinearMap.add_apply, Units.smul_def, Int.coe_negOnePow_natCast]
  change _ = evaluateCoordinate X K S.identify (p+1) (q+1) (n+1) (by omega) i
    ((((K.total up).d n (n+1)) ▷ ((chains A).obj i).X (p+1))
      (t ⊗ₜ[A] Finsupp.single α (1 : A))) +
    (-1 : ℤ)^n • ((((K.total up).X n ◁ ((chains A).obj i).d (p+1) p) ≫
      evaluateCoordinate X K S.identify p (q+1) n (by omega) i)
      (t ⊗ₜ[A] Finsupp.single α (1 : A)))
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, apply_boundary]
  exact (interior_on_one X K S p q n h α t).symm

theorem bottom_move (n : ℕ) :
    (((K.total up).d n (n+1) ▷ ((chains A).obj i).X (n+1)) ≫
        evaluateCoordinate X K S.identify (n+1) 0 (n+1) (by omega) i) +
      (n : ℤ).negOnePow •
        (((K.total up).X n ◁ ((chains A).obj i).d (n+1) n) ≫
          evaluateCoordinate X K S.identify n 0 n (by omega) i) = 0 := by
  refine ext_on_generator (A := A) (P := (show Type from level (n+1) ⟶ i))
    (U := (K.total up).X n) (V := (X.obj i).X 0) _ _ ?_
  intro t α
  simp only [ModuleCat.hom_add, LinearMap.add_apply, Units.smul_def, Int.coe_negOnePow_natCast]
  change evaluateCoordinate X K S.identify (n+1) 0 (n+1) (by omega) i
    ((((K.total up).d n (n+1)) ▷ ((chains A).obj i).X (n+1))
      (t ⊗ₜ[A] Finsupp.single α (1 : A))) +
    (-1 : ℤ)^n • ((((K.total up).X n ◁ ((chains A).obj i).d (n+1) n) ≫
      evaluateCoordinate X K S.identify n 0 n (by omega) i)
      (t ⊗ₜ[A] Finsupp.single α (1 : A))) = 0
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, apply_boundary]
  exact bottom_on_one X K S n α t

theorem vertex_move (n : ℕ) :
    evaluateCoordinate X K S.identify 0 n n (Nat.zero_add _) i ≫ (X.obj i).d n (n+1) =
      (((K.total up).d n (n+1) ▷ ((chains A).obj i).X 0) ≫
        evaluateCoordinate X K S.identify 0 (n+1) (n+1) (Nat.zero_add _) i) := by
  refine ext_on_generator (A := A) (P := (show Type from level 0 ⟶ i))
    (U := (K.total up).X n) (V := (X.obj i).X (n+1)) _ _ ?_
  intro t α
  change (X.obj i).d n (n+1) (evaluateCoordinate X K S.identify 0 n n (Nat.zero_add _) i
    (t ⊗ₜ[A] Finsupp.single α (1 : A))) =
      evaluateCoordinate X K S.identify 0 (n+1) (n+1) (Nat.zero_add _) i
        ((((K.total up).d n (n+1)) ▷ ((chains A).obj i).X 0)
          (t ⊗ₜ[A] Finsupp.single α (1 : A)))
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply]
  exact (vertex_on_one X K S n α t).symm

end
end GLCFaceEvaluationCochain
