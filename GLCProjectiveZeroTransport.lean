import GLCProjectiveZeroPoint
import GLCProjectiveRigidModel

/-! Apply the checked contraction after forgetting scalars and transport the two projections to the pointwise value. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Cartier Cartier.Augmentation DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable (k : Type u) [Field k]
local notation "S" => ShortComplex.map (DeRham.total k) (forgetK k)
local notation "M" => ShortComplex.map (Rigid.modes k) (forgetK k)
local notation "A" => window S
local notation "B" => window M
abbrev globalSections := RGamma.gamma (model k).carrier
local notation "E" => globalSections k

def transport (X : ShortComplex (ModuleCat.{u} k)) :=
  evaluate (forgetK k) (Iso.refl (X.map (forgetK k)))

def contract : HomotopyEquiv A B :=
  ((HomotopyEquiv.ofIso (transport k (DeRham.total k)).symm).trans
    ((forgetK k).mapHomotopyEquiv (Rigid.full k))).trans
      (HomotopyEquiv.ofIso (transport k (Rigid.modes k)))

theorem eval_component (x : DeRham.Pairs k) :
    (contract k).hom.f 0 x = Rigid.atZero k x := rfl

theorem trace_component (x : Cech.Intersection k) :
    (contract k).hom.f 2 x = DeRham.residue k x := rfl

def readout : (E).obj (replacement k) ⟶ B := (signedChain k).hom ≫ (contract k).hom

theorem read_at_zero (x : ((E).obj (replacement k)).X 0) :
    (readout k).f 0 x = Rigid.atZero k (first k x) := rfl

theorem read_residue (x : ((E).obj (replacement k)).X 2) :
    (readout k).f 2 x = DeRham.residue k (last k x) := rfl

def pointProjection : (signedCocone k).pt ≅ Q.obj B :=
  asIso (Q.map (contract k).hom)

theorem projected_unit :
    (signedCocone k).ι.app (CostructuredArrow.mk (𝟙 (Q.obj (original k)))) ≫
      (pointProjection k).hom = Q.map ((E).map (augment k) ≫ readout k) := by
  rw [signed_unit, readout, ← Category.assoc]
  exact (Q.map_comp ((E).map (augment k) ≫ (signedChain k).hom) (contract k).hom).symm

end
end GLC1.ProjectiveLine.RegularDR
