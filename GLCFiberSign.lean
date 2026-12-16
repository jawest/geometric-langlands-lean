import GLCFiberPrism
import GLCMappingSingle

/-! # A nonzero two-simplex from a shifted line -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone
open ConnectiveFiber
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

open Simplicial PathPrism
variable (k : Type u) [Field k] [Linear k A]

/-- Test the shifted second summand on a genuine Moore edge. -/
def testEdge : (mappingModule k (G⟦(-2 : ℤ)⟧) (obj f)) _⦋1⦌ :=
  cochainEdge k _ _ (Cochain.mk fun i j h =>
    (G.XIsoOfEq (show i + -2 = j + -1 by omega)).hom ≫ (mappingCone.inr f).f (j + -1))

/-- The first triangle of the prism on that edge. -/
def testPrism : (mappingModule k (G⟦(-2 : ℤ)⟧) G) _⦋2⦌ :=
  (whisker k (G⟦(-2 : ℤ)⟧) f).app _
    (((mappingModule k _ (obj f)).σ 0).hom (testEdge f k),step (0 : Fin 2))

theorem testPrism_sign :
    ((simplexRead k (G⟦(-2 : ℤ)⟧) G 2).hom (testPrism f k)).v 2 0 (by decide) =
      -(𝟙 (G.X 0)) := by
  rw [testPrism, prism_first, testEdge, simplexRead_cochainEdge,
    Cochain.comp_v _ _ _ 2 1 0 (by decide) (by decide), Cochain.mk_v, trace, Cochain.mk_v]
  change ((G.XIsoOfEq (rfl : (0 : ℤ) = 0)).hom ≫ (mappingCone.inr f).f 0) ≫
    (-((mappingCone.snd f).v 0 0 (add_zero _))) = _
  rw [XIsoOfEq_rfl,Iso.refl_hom,Category.id_comp,comp_neg,mappingCone.inr_f_snd_v]

section
private abbrev line := singleAt (ModuleCat.of ℚ ℚ) 0

/-- On the rational line the two-simplex distinguishes the opposite sign. -/
theorem line_sign :
    let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
    let z := ((simplexRead ℚ (line⟦(-2 : ℤ)⟧) line 2).hom
      (testPrism (0 : line ⟶ line) ℚ)).v 2 0 (by decide)
    let c := (e.inv ≫ z ≫ e.hom).hom (1 : ℚ)
    c = -1 ∧ c ≠ 0 ∧ c ≠ 1 := by
  dsimp only
  rw [testPrism_sign,neg_comp,comp_neg,Category.id_comp,Iso.inv_hom_id]
  change (- (1 : ℚ)) = -1 ∧ (- (1 : ℚ)) ≠ 0 ∧ (- (1 : ℚ)) ≠ 1
  norm_num
end

end GLCFoundations.FiberCone
