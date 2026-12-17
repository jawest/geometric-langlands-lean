import GLCProjectiveRigidPull

/-! The induced endomorphism of the actual shifted homology multiplies the logarithmic class by two. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Polynomial TwoChart DeRham Cech Sections
variable (k : Type u) [Field k]
local notation "δ₀" => sectionDifference k 0
local notation "δ₁" => sectionDifference k (-2)
open scoped ZeroObject
open Cartier.Augmentation
local notation "V" => ModuleCat.of k k
local notation "Z" => nullModule k
open HomologicalComplex CochainComplex.ShiftSequence
local notation "K" => window (based k)
local notation "R" => window (topLine k)

def action : (coefficients k (-1)).homology 0 ⟶ (coefficients k (-1)).homology 0 :=
  homologyMap ((shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1-(-1 : ℤ))).map
    (chain (squareBased k))) 0

theorem class_natural {C : Type*} [Category C] [Abelian C] {A : CochainComplex C ℤ}
    (f : A ⟶ A) (i j : ℤ) (hj : (ComplexShape.up ℤ).next i = j) (hz : A.d i j = 0) :
    ((A.iCyclesIso i j hj hz).inv ≫ A.homologyπ i) ≫ homologyMap f i =
      f.f i ≫ (A.iCyclesIso i j hj hz).inv ≫ A.homologyπ i := by
  have h : (A.iCyclesIso i j hj hz).inv ≫ cyclesMap f i =
      f.f i ≫ (A.iCyclesIso i j hj hz).inv := by
    rw [← cancel_mono (A.iCycles i), Category.assoc, Category.assoc, cyclesMap_i,
      iCyclesIso_inv_hom_id_assoc, iCyclesIso_inv_hom_id, Category.comp_id]
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, h, Category.assoc]

theorem last_map : (chain (squareBased k)).f 2 = ModuleCat.ofHom (logForm k) := by
  have h := congrArg (fun f => f.τ₃) (square_forget k)
  change (squareBased k).τ₃ ≫ 𝟙 _ = 𝟙 _ ≫ (squareMap k).τ₃ at h
  rw [Category.comp_id, Category.id_comp] at h
  exact h

theorem shift_class_natural {C : Type*} [Category C] [Abelian C] {A : CochainComplex C ℤ}
    (f : A ⟶ A) (i j : ℤ) (hj : (ComplexShape.up ℤ).next i = j) (hz : A.d i j = 0)
    (a n : ℤ) (e : n+a=i) (g : A.X i ⟶ A.X i) (hg : f.f i = g) :
    (((A.iCyclesIso i j hj hz).inv ≫ A.homologyπ i) ≫ (shiftIso C n a i e).inv.app A) ≫
      homologyMap ((shiftFunctor (CochainComplex C ℤ) n).map f) a =
    g ≫ ((A.iCyclesIso i j hj hz).inv ≫ A.homologyπ i) ≫ (shiftIso C n a i e).inv.app A := by
  have h : (shiftIso C n a i e).inv.app A ≫
      homologyMap ((shiftFunctor (CochainComplex C ℤ) n).map f) a =
      homologyMap f i ≫ (shiftIso C n a i e).inv.app A :=
    ((shiftIso C n a i e).inv.naturality f).symm
  rw [Category.assoc, h, ← Category.assoc, class_natural, hg, Category.assoc]

theorem shifted_natural :
    shiftedClass k ≫ action k = ModuleCat.ofHom (logForm k) ≫ shiftedClass k :=
  shift_class_natural (chain (squareBased k)) 2 3 (ComplexShape.next_eq' _ rfl)
    (CochainComplex.of_d _ _ _ (2 : ℤ)) 0 (1-(-1)) (by decide) _ (last_map k)

private theorem apply_square {U W : ModuleCat.{u} k} (f : U ⟶ W) (a : U ⟶ U)
    (b : W ⟶ W) (h : f ≫ b = a ≫ f) (x : U) (e : a x = (2 : k) • x) :
    b (f x) = (2 : k) • f x := by
  rw [← ModuleCat.comp_apply, h, ModuleCat.comp_apply, e, map_smul]

theorem scale :
    action k (shiftedClass k (dlog k)) = (2 : k) • shiftedClass k (dlog k) :=
  apply_square k (shiftedClass k) (ModuleCat.ofHom (logForm k)) (action k)
    (shifted_natural k) (dlog k) (log_dlog k)

theorem scale_test : (shifted k).hom (action k (shiftedClass k (dlog k))) = (2 : k) := by
  rw [scale, map_smul, witness, smul_eq_mul, mul_one]

end
end GLC1.ProjectiveLine.Rigid
