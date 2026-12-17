import GLCProjectiveRGammaCompute
import GLCProjectiveAugmentSign

/-! Pointwise RΓ of the ordinary pushed complex on the signed two-chart model. The colimit is taken along the actual localization of ℤ-indexed complexes. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open DerivedCategory Augmentation Cohomology AlgebraicGeometry TwoChart
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cohomology.enough

variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]
local notation "X₀" => model k

omit [NeZero p] in
theorem lower : (resolved k p).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi => resolved_bounded k p i (.inl hi)

attribute [local instance] lower

/-- A concrete comparison with the bounded-below injective model. -/
def injectiveComparison :
    Q.obj (window ((DeRham.total k).map (forgetK k))) ≅
      Q.obj ((gamma (X₀).carrier).obj (injectives (resolved k p))) :=
  (Q.mapIso (deRhamIso k p)).symm ≪≫ sectionComparison (resolved k p) (resolved_acyclic k p)

def evaluatedCocone : Cocone (diagram (Augmentation.pushed k p)) :=
  compute (Augmentation.comparison k p) (resolved_acyclic k p)

def evaluatedColimit : IsColimit (evaluatedCocone k p) :=
  computeUniversal (Augmentation.comparison k p) (resolved_acyclic k p) (comparison_quasiIso k p)

/-- Use the already checked chain isomorphism after taking Γ. -/
def signedCocone : Cocone (diagram (Augmentation.pushed k p)) :=
  (evaluatedCocone k p).extend (Q.map (deRhamIso k p).hom)

theorem signed_value :
    (signedCocone k p).pt = Q.obj (window ((DeRham.total k).map (forgetK k))) := rfl

def signedColimit : IsColimit (signedCocone k p) :=
  let e : (evaluatedCocone k p).pt ≅ Q.obj (window ((DeRham.total k).map (forgetK k))) :=
    Q.mapIso (deRhamIso k p)
  IsColimit.extendIso e.hom (evaluatedColimit k p)

theorem signed_unit :
    (signedCocone k p).ι.app (CostructuredArrow.mk (𝟙 (Q.obj (Augmentation.pushed k p)))) =
      Q.map ((gamma (X₀).carrier).map (Augmentation.comparison k p) ≫ (deRhamIso k p).hom) := by
  rw [Q.map_comp]
  exact compute_unit (Augmentation.comparison k p) (resolved_acyclic k p) =≫ Q.map (deRhamIso k p).hom

theorem hasRGamma :
    CategoryTheory.Functor.HasPointwiseLeftKanExtensionAt Q
      (value (X₀).carrier) (Q.obj (Augmentation.pushed k p)) :=
  ⟨⟨⟨_, signedColimit k p⟩⟩⟩

/-- The signed model is canonically isomorphic to every other pointwise value. -/
def canonical {s : Cocone (diagram (Augmentation.pushed k p))} (h : IsColimit s) :
    Q.obj (window ((DeRham.total k).map (forgetK k))) ≅ s.pt :=
  (signedColimit k p).coconePointUniqueUpToIso h

theorem canonical_unit {s : Cocone (diagram (Augmentation.pushed k p))} (h : IsColimit s) :
    Q.map ((gamma (X₀).carrier).map (Augmentation.comparison k p) ≫ (deRhamIso k p).hom) ≫
      (canonical k p h).hom = s.ι.app (CostructuredArrow.mk (𝟙 (Q.obj (Augmentation.pushed k p)))) := by
  rw [← signed_unit]
  exact (signedColimit k p).comp_coconePointUniqueUpToIso_hom h _

end
end GLC1.ProjectiveLine.Cartier.RGamma
