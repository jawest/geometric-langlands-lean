import GLCAffineCartierMatching

/-!
# Cartier functors on two-chart matching data

Transitions go from the zero chart to the infinity chart by inversion.
The connection transition incorporates the factor −X² from the chain rule.
-/

open CategoryTheory Polynomial GLCAffineOperator TensorProduct
namespace GLCAffineCartier.TwoChart
open Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]

def moduleTransitions : Transitions.{u} (Chart (baseOpen k)) where
  sections := {
    obj := fun X => X.overlap.obj
    map := fun f x => (downstairs k).ι.map f.overlap x
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  arrow X Y := Change X.overlap Y.overlap
  run a := a.hom

def connectionTransitions : Transitions.{u} (Chart (diffOpen k p)) where
  sections := {
    obj := fun X => X.overlap.obj.carrier
    map := fun f x => ((upstairs k p).ι.map f.overlap).hom x
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  arrow X Y := DifferentialChange X.overlap Y.overlap
  run a := a.hom

abbrev Modules := Matching (moduleTransitions k)
abbrev Connections := Matching (connectionTransitions k p)

/-- The two localization comparisons, assembled one chart at a time. -/
def onChart : Chart (baseOpen k) ≌ Chart (diffOpen k p) :=
  chartEquivalence (GLCAffineCartier.equivalence k p) (onOpen k p)
    (scalarIso k p) (kernelIso k p) (local_unit k p) (local_counit k p)

variable {k}
local notation "B" => AwayX k
local notation "B₀" => LaurentBase k p
local notation "G" => CategoryTheory.Equivalence.functor (onOpen k p)
local notation "H" => CategoryTheory.Equivalence.inverse (onOpen k p)
local notation "A₀" => ObjectProperty.FullSubcategory (downstairs k)
local notation "A₁" => ObjectProperty.FullSubcategory (upstairs k p)
attribute [local instance] baseAction pullAction

theorem transition_tensor {M N : A₀} (a : Change M N) (b : B) (m : M.obj) :
    (extendChange p a).hom (laurentTensorEquiv p M (b ⊗ₜ[B₀] m)) =
      laurentTensorEquiv p N (inversion k b ⊗ₜ[B₀] a.hom m) := by
  rw [laurentTensor_tmul, differentialChange_laurent, unit_square, laurentTensor_tmul]

theorem extend_square {M N L R : A₀} (a : Change M N) (c : Change L R)
    (f : M ⟶ L) (g : N ⟶ R)
    (h : ∀ x : M.obj, (downstairs k).ι.map g (a.hom x) = c.hom ((downstairs k).ι.map f x))
    (z : ((G).obj M).obj.carrier) :
    ((upstairs k p).ι.map ((G).map g)).hom ((extendChange p a).hom z) =
      (extendChange p c).hom (((upstairs k p).ι.map ((G).map f)).hom z) := by
  obtain ⟨w, rfl⟩ := (laurentTensorEquiv p M).surjective z
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    rw [transition_tensor, laurentTensor_natural, laurentTensor_natural, transition_tensor, h]

theorem kernel_square {M N L R : A₁} (a : DifferentialChange M N) (c : DifferentialChange L R)
    (f : M ⟶ L) (g : N ⟶ R)
    (h : ∀ x : M.obj.carrier, ((upstairs k p).ι.map g).hom (a.hom x) =
      c.hom (((upstairs k p).ι.map f).hom x)) (z : ((H).obj M).obj) :
    (downstairs k).ι.map ((H).map g) ((horizontalChange a).hom z) =
      (horizontalChange c).hom ((downstairs k).ι.map ((H).map f) z) :=
  Subtype.ext (h (inclusion M z))

variable (k)

def pullTransitions : Transport (moduleTransitions k) (connectionTransitions k p)
    (onChart k p).functor where
  send a := extendChange p a
  inverse a b h := extend_leftInverse p a b h
  square {X Y} f := extend_square p X.forward Y.forward f.zero.overlap f.infinity.overlap f.square

def fixedTransitions : Transport (connectionTransitions k p) (moduleTransitions k)
    (onChart k p).inverse where
  send a := horizontalChange a
  inverse a b h := horizontal_leftInverse a b h
  square {X Y} f := kernel_square p X.forward Y.forward f.zero.overlap f.infinity.overlap f.square

/-- Equivalence of supplied matching data for the two charts and their Laurent overlap. -/
def matchingEquivalence : Modules k ≌ Connections k p :=
  pairEquivalence (onChart k p) (pullTransitions k p) (fixedTransitions k p)
    (fun X x => (unit_square_horizontal p X.forward x).symm)
    (fun Y y => counit_square Y.forward y)

end
end GLCAffineCartier.TwoChart
