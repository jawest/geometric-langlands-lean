import GLCProjectiveInferFrames
import GLCProjectiveAFrameGlobal

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

open AFrame Cohomology GLCAffineTildeHomUnique
open KUniversal (extract extract_num)
local notation "A" => DualNumber k[X]
local notation "𝓊" => Iso.hom (GLCAffineTildeUnit.sheafIso (R := A))

theorem unchanged (b : A) (hb : b.fst = 1) :
    (pull (fiber k)).map (scale b ≫ 𝓊) ≫ (pullUnitIso (fiber k)).hom =
    (pull (fiber k)).map 𝓊 ≫ (pullUnitIso (fiber k)).hom := by
  apply ((schemeAdj (fiber k)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left,
    pullUnitIso_transpose]
  apply hom_ext_of_numerator
  intro a
  change (toPushUnit (fiber k)).val.app (op ⊤) (extract (R := A) ⊤
    ((scale b).val.app (op ⊤) (numerator (ModuleCat.of A A) ⊤ a))) =
    (toPushUnit (fiber k)).val.app (op ⊤) (extract (R := A) ⊤
      (numerator (ModuleCat.of A A) ⊤ a))
  rw [scale_num, extract_num, extract_num, toPushUnit_app, toPushUnit_app, fiber,
    pull_const, pull_const]
  change StructureSheaf.toOpen k[X] ⊤ (b.fst * (show A from a).fst) =
    StructureSheaf.toOpen k[X] ⊤ (show A from a).fst
  rw [hb,one_mul]

variable (k)
local notation "x₀" => mixed k
local notation "y₀" => InfLine.trivial k Model.geometric true
local notation "Q₀" => chartIso k (lineUnit x₀)
def undoIso : sectionsLine x₀ ≅ sectionsLine y₀ := by
  let f : x₀ ≅ y₀ := ⟨undo k,Groupoid.inv (undo k),Groupoid.comp_inv _,Groupoid.inv_comp _⟩
  let g := (realization k true).mapIso f
  exact g

def changed := frames (S := sectionsLine x₀) (w := lineUnit y₀) (undoIso k)

theorem lifted (i : Side.{u}) :
    (changed k i).hom = (Q₀ i).hom ≫ scale (step (X : k[X])).val := by
  apply ((schemeAdj (chart k i)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  have h : (schemeAdj (chart k i)).homEquiv (sectionsLine x₀) _ (Q₀ i).hom = proj k (lineUnit x₀) i :=
    ((schemeAdj (chart k i)).homEquiv _ _).apply_symm_apply _
  rw [h]
  have e : Effective.factor (undo k) i = (step (X : k[X])).val := by
    rw [Effective.factor, undo_unit]
    cases i <;> rfl
  rw [← e]
  exact (legs (S := sectionsLine x₀) (w := lineUnit y₀) (undoIso k) i).trans
    (map_chart (undo k) i)

theorem same_reduction (i : Side.{u}) :
    (pull (fiber k)).map ((changed k i).hom ≫ 𝓊) ≫ (pullUnitIso (fiber k)).hom =
    (pull (fiber k)).map ((Q₀ i).hom ≫ 𝓊) ≫ (pullUnitIso (fiber k)).hom := by
  rw [lifted, Category.assoc, Functor.map_comp, Category.assoc, unchanged (step (X : k[X])).val rfl,
    ← Category.assoc, ← Functor.map_comp]

theorem changed_one : extractedTransition (changed k) = 1 := by
  refine (transition_of_iso (S := sectionsLine x₀) y₀ (undoIso k)).trans ?_
  change step (Cech.overlapCoordinate k 0) = 1
  rw [map_zero, step_zero]

theorem rational :
    extractedTransition (changed ℚ) ≠ extractedTransition (chartIso ℚ (lineUnit (mixed ℚ))) ∧
    nabla (mixed ℚ) ≫ forgetMap (onForms (undo ℚ)) =
      forgetMap (onLine (undo ℚ)) ≫ nabla (InfLine.trivial ℚ .geometric true) := by
  refine ⟨fun e => ?_, naturality (undo ℚ)⟩
  have h := rational_reread
  rw [← e,changed_one] at h
  exact zero_ne_one (α := ℚ) h

end
end GLC1.ProjectiveLine.Infer
