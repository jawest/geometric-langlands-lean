import GLCJetSymTransport

/-! The actual interchange of factors induces the jet braiding.
Both directions of the monoidal equivalence preserve it. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Sym
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 128
set_option synthInstance.maxHeartbeats 220000
open Cat Ten

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable (U : Atlas k R s A)
open CategoryTheory.MonoidalCategory
open Functor.LaxMonoidal
local notation "E" => Cat.equivalence U

def jetSwap (X Y : JetsObj U) : X ⊗ Y ≅ Y ⊗ X :=
  (integrate U).mapIso (exchange U ((differentiate U).obj X) ((differentiate U).obj Y))

instance jetSym : SymmetricCategory (JetsObj U) where
  toBraidedCategory := braidedCategoryOfFaithful (E).inverse (jetSwap U)
    (fun _ _ => Subtype.ext rfl)
  symmetry X Y := by
    apply Subtype.ext
    exact LinearMap.ext fun z => (TensorProduct.comm R X.base.M Y.base.M).symm_apply_apply z

instance diffBraided : (E).inverse.Braided where
  braided _ _ := Subtype.ext rfl

instance intBraided : (E).functor.Braided where
  braided X Y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (TensorProduct.comm R X.base.M Y.base.M) ((μ (integrate U) X Y).1 x) =
      (μ (integrate U) Y X).1 ((TensorProduct.comm R X.base.M Y.base.M) x)
    rw [int_tensor,int_tensor]
    rfl

theorem unit_monoidal : NatTrans.IsMonoidal (E).unit := inferInstance

theorem counit_monoidal : NatTrans.IsMonoidal (E).counit := inferInstance

end
end GLCJet.Tower.Sym
