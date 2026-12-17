import GLCProjectiveDeformProbe
import GLCProjectiveZeroClasses

/-! Passage to the pointwise right-derived value of the signed two-chart de Rham complex. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

/-- After forgetting scalars the tangent complex presents the shift of the
pointwise right-derived global sections of the actual signed differential. -/
def pointwise : Q.obj ((forgetComplex k).obj (tangent k)) ≅
    (RegularDR.signedCocone k).pt⟦(1 : ℤ)⟧ :=
  Q.mapIso (shiftComparison k 1) ≪≫ (Q.commShiftIso (1 : ℤ)).app (signedAb k)

def pointwiseUniversal {s : Cocone (Cartier.RGamma.diagram (RegularDR.original k))}
    (h : IsColimit s) : Q.obj ((forgetComplex k).obj (tangent k)) ≅ s.pt⟦(1 : ℤ)⟧ :=
  pointwise k ≪≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso (RegularDR.canonical k h)

def probePoint (m : ℤ) : Q.obj (probe k m) ≅
    (RegularDR.signedCocone k).pt⟦(1-m : ℤ)⟧ :=
  Q.mapIso (probeChain k m) ≪≫ (Q.commShiftIso (1-m)).app (signedAb k)

def probeGroup (m i j : ℤ) (h : 1-m+i = j) :
    (probe k m).homology i ≅ RegularDR.group k j :=
  shiftedGroup (probeChain k m) i j h ≪≫ (RegularDR.compareGroup k j).symm

theorem probe_other (m i : ℤ) (h : i ≠ m-1) (h' : i ≠ m+1) :
    IsZero ((probe k m).homology i) :=
  (RegularDR.other_degrees k (1-m+i) (by omega) (by omega)).of_iso
    (probeGroup k m i _ rfl)

def evaluateGauge (m : ℤ) :
    (probe k m).homology (m-1) ≅ AddCommGrp.of k :=
  probeGroup k m (m-1) 0 (by omega) ≪≫ RegularDR.evaluation k

def readResidue (m : ℤ) :
    (probe k m).homology (m+1) ≅ AddCommGrp.of k :=
  probeGroup k m (m+1) 2 (by omega) ≪≫ RegularDR.residue k

theorem ordinary_H0 : IsZero ((probe k 0).homology 0) :=
  probe_other k 0 0 (by decide) (by decide)

/-- Lift an actual signed de Rham cycle, then compare its class in the
pointwise value. -/
theorem probe_cycle (m i j : ℤ) (h : 1-m+i = j) (x : (signedAb k).cycles j) :
    (probeGroup k m i j h).hom ((probe k m).homologyπ i
      (representative (probeChain k m) i j h x)) = RegularDR.fromCycles k j x := by
  have e : representative (probeChain k m) i j h ≫ (probe k m).homologyπ i ≫
      (probeGroup k m i j h).hom = RegularDR.fromCycles k j := by
    rw [← Category.assoc, representative_class, probeGroup, Iso.trans_hom,
      Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  exact CategoryTheory.congr_fun e x

end
end GLC1.ProjectiveLine.Linearized
