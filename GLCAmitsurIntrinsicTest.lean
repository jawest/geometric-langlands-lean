import GLCAmitsurIntrinsicWord
import GLCAmitsurCupTest

/-! Compose a normalized edge with the degeneracy of a boundary vertex.
Read a signed, nondegenerate entry over the Gaussian cover. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom


section
variable {k : Type u} [CommRing k] {X : Type v} (C : DgModel.{u,u,v} k X) (E F G H : X)


theorem edge_vertex (g : (C.hom F G).X (-1)) (f : (C.hom E F).X 0)
    (hf : ((C.hom E F).d 0 1).hom f = 0) :
    (topRead C E G 1).hom (multiply C E F G (edge C F G g)
       (((space C E F).σ 0).hom (vertex C E F f hf))) =
      C.comp (show (0:ℤ)+(-1) = -1 by decide) f g := by
  have e : (space C E F).σ (0 : Fin 1) ≫
      (space C E F).map (back (show 1+0 = 1 from rfl)).op = 𝟙 _ := by
    change (space C E F).map (SimplexCategory.σ (0 : Fin 1)).op ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp,← op_comp,
      show back (show 1+0=1 from rfl) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from Subsingleton.elim _ _,
      op_id, CategoryTheory.Functor.map_id]
  have t : ((space C E F).map (back (show 1+0=1 from rfl)).op).hom
      (((space C E F).σ 0).hom (vertex C E F f hf)) = vertex C E F f hf :=
    congrArg (fun z => ModuleCat.Hom.hom z (vertex C E F f hf)) e
  rw [multiply_read, sumCuts_left, sumCuts_zero, back_full, front_full, op_id,
      CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      ModuleCat.hom_id,LinearMap.id_apply, LinearMap.id_apply,topRead_degenerate,
      map_zero,LinearMap.zero_apply,zero_add,t,read_vertex,read_edge]
  rfl

end

open GLCAmitsurProdTest (E F G)
open GLCAmitsurCupTest (C first second mixed readOne scalar)
open GLCAmitsurGaussian (coeff)
open GLCAmitsurRoof (portion)
open GLCAmitsurLong (simplicialWord)
open GLCAmitsurWord (productStep)

abbrev gaussianDG := model ℚ C
abbrev born := productStep C (portion E) (portion F) (-1) first

theorem born_closed : ((gaussianDG.hom E F).d 0 1).hom born = 0 := by
  have t := GLCAmitsurWordDG.delta_sq first
  rw [GLCAmitsurWordDG.delta_eq,GLCAmitsurWordDG.delta_eq] at t
  change GLCAmitsurWordDG.delta C (portion E) (portion F) 0 born = 0
  rw [GLCAmitsurWordDG.delta_eq]
  exact t

def rising : (simplicialWord E F C) _⦋1⦌ :=
  ((simplicialWord E F C).σ 0).hom (vertex gaussianDG E F born born_closed)

def later : (simplicialWord F G C) _⦋1⦌ := edge gaussianDG F G second

def actual : (simplicialWord E G C) _⦋1⦌ :=
  ((wordComp C E F G).app (op ⦋1⦌)).hom (later ⊗ₜ[ℚ] rising)

theorem actual_mixed : (topRead gaussianDG E G 1).hom actual = mixed :=
  edge_vertex gaussianDG E F G second born born_closed

theorem gaussian_sign :
    scalar (readOne coeff (GLCAmitsurWord.readRows
       ((topRead gaussianDG E G 1).hom actual).val ⦋0⦌ ⦋1⦌ GLCAmitsurCupTest.edge)) = -1 := by
  rw [actual_mixed]
  exact GLCAmitsurCupTest.sign

theorem nondegenerate (x : (simplicialWord E G C) _⦋0⦌) :
    actual ≠ ((simplicialWord E G C).σ 0).hom x := by
  intro e
  have z := actual_mixed.symm.trans ((congrArg (topRead gaussianDG E G 1).hom e).trans
    (topRead_degenerate gaussianDG E G 0 x))
  have h := GLCAmitsurCupTest.sign
  rw [show mixed = 0 from z] at h
  change scalar (readOne coeff (GLCAmitsurBarTwo.pre _
    (0 : GLCAmitsurNaturalityTriple.Entries _ _))) = -1 at h
  rw [map_zero,readOne,map_zero,map_zero] at h
  simp [scalar] at h

end GLCAmitsurIntrinsic
