import GLCFaceCoordinateEvaluation
import GLCEvaluationCancellation

open CategoryTheory CategoryTheory.Preadditive
open scoped BigOperators
namespace GLCFaceEvaluationRoute
open GLCSimplexFaces GLCFaceCoordinateEvaluation GLCFirstQuadrantCoordinates
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable (X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)

/-- The vertical columns and signed horizontal arrows are those of a
strict faces-only functor. No descent or flatness assumption is used here. -/
structure Fits where
  identify (p : ℕ) : K.X p ≅ X.obj (level p)
  horizontal (p : ℕ) :
    K.d p (p+1) ≫ (identify (p+1)).hom =
      ∑ j : Fin (p+2), (-1 : ℤ)^j.val • ((identify p).hom ≫ X.map (face p j))

variable (S : Fits X K)

theorem horizontal_then_face (p : ℕ) {i : Faces} (α : level (p+1) ⟶ i) :
    K.d p (p+1) ≫ (S.identify (p+1)).hom ≫ X.map α =
      ∑ j : Fin (p+2), (-1 : ℤ)^j.val •
        ((S.identify p).hom ≫ X.map (face p j ≫ α)) := by
  rw [← Category.assoc, S.horizontal, sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [zsmul_comp, Category.assoc, CategoryTheory.Functor.map_comp]

theorem vertical_then_face (p q : ℕ) {i : Faces} (α : level p ⟶ i) :
    (K.X p).d q (q+1) ≫ ((S.identify p).hom ≫ X.map α).f (q+1) =
      ((S.identify p).hom ≫ X.map α).f q ≫ (X.obj i).d q (q+1) :=
  (((S.identify p).hom ≫ X.map α).comm q (q+1)).symm

theorem horizontal_at (p q : ℕ) {i : Faces} (α : level (p+1) ⟶ i) :
    (K.d p (p+1)).f q ≫ (S.identify (p+1)).hom.f q ≫ (X.map α).f q =
      ∑ j : Fin (p+2), (-1 : ℤ)^j.val •
        ((S.identify p).hom.f q ≫ (X.map (face p j ≫ α)).f q) := by
  have h := congrArg ((HomologicalComplex.eval (ModuleCat.{u} A) up q).map)
    (horizontal_then_face X K S p α)
  rw [Functor.map_sum] at h
  simp only [Functor.map_zsmul, CategoryTheory.Functor.map_comp] at h ⊢
  exact h

theorem horizontal_apply (p q : ℕ) {i : Faces} (α : level (p+1) ⟶ i)
    (x : (K.X p).X q) :
    (X.map α).f q ((S.identify (p+1)).hom.f q ((K.d p (p+1)).f q x)) =
      ∑ j : Fin (p+2), (-1 : ℤ)^j.val •
        (X.map (face p j ≫ α)).f q ((S.identify p).hom.f q x) := by
  change ((K.d p (p+1)).f q ≫ (S.identify (p+1)).hom.f q ≫ (X.map α).f q).hom x = _
  rw [horizontal_at X K S p q α, ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

theorem interior_project_value (p q n : ℕ) (h : p+q+1=n) (t : (K.total up).X n) :
    project K (p+1) (q+1) (n+1) (by omega) ((K.total up).d n (n+1) t) =
      (K.d p (p+1)).f (q+1) (project K p (q+1) n (by omega) t) +
        (-1 : ℤ)^(p+1) • ((K.X (p+1)).d q (q+1)
          (project K (p+1) q n (by omega) t)) := by
  have hh := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (differential_to_interior K p q n h)) t
  rw [ModuleCat.hom_add, LinearMap.add_apply, Units.smul_def, Units.val_pow_eq_pow_val] at hh
  exact hh

theorem bottom_project_value (n : ℕ) (t : (K.total up).X n) :
    project K (n+1) 0 (n+1) (by omega) ((K.total up).d n (n+1) t) =
      (K.d n (n+1)).f 0 (project K n 0 n (by omega) t) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (differential_to_bottom K n)) t

theorem vertex_project_value (n : ℕ) (t : (K.total up).X n) :
    project K 0 (n+1) (n+1) (Nat.zero_add _) ((K.total up).d n (n+1) t) =
      (K.X 0).d n (n+1) (project K 0 n n (Nat.zero_add _) t) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (GLCAmitsurTotalCone.differential_to_vertex K n)) t

end
end GLCFaceEvaluationRoute
