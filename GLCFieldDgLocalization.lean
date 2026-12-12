import GLCDgHZero

/-!
# Ordinary localization of the field dg model

Between split complexes, a quasi-isomorphism is already a chain
isomorphism, by the canonical cohomology comparison. Using the explicit
chain homotopy splittings, every quasi-isomorphism over a field is a
chain homotopy equivalence. Thus the ordinary H⁰ comparison with the
derived category requires no additional morphisms. This is not a
construction of a dg localization or its stable nerve.
-/

open CategoryTheory CategoryTheory.Category HomologicalComplex

set_option warningAsError true

universe u

namespace GLCFoundations

variable {k : Type u} [Field k]

private abbrev fieldCochain (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ

local notation "Ch" => fieldCochain k
local notation "c" => ComplexShape.up ℤ

/-- Cohomology of a zero-differential complex identifies naturally with its terms. -/
theorem zeroDifferentialHomologyIso_naturality {V W : ℤ → ModuleCat.{u} k}
    (f : zeroDifferentialComplex V ⟶ zeroDifferentialComplex W) (i : ℤ) :
    homologyMap f i ≫ (zeroDifferentialHomologyIso W i).hom =
      (zeroDifferentialHomologyIso V i).hom ≫ f.f i := by
  let S := zeroDifferentialComplex V
  let T := zeroDifferentialComplex W
  have hV : S.homologyπ i ≫ (zeroDifferentialHomologyIso V i).hom = S.iCycles i := by
    change S.homologyπ i ≫ (S.isoHomologyπ _ i rfl rfl).inv ≫ S.iCycles i = _
    rw [isoHomologyπ_hom_inv_id_assoc]
  have hW : T.homologyπ i ≫ (zeroDifferentialHomologyIso W i).hom = T.iCycles i := by
    change T.homologyπ i ≫ (T.isoHomologyπ _ i rfl rfl).inv ≫ T.iCycles i = _
    rw [isoHomologyπ_hom_inv_id_assoc]
  apply (cancel_epi (S.homologyπ i)).mp
  rw [← assoc, homologyπ_naturality, assoc, hW, ← assoc, hV]
  exact cyclesMap_i f i

/-- Between zero-differential field complexes, quasi-isomorphism is strict isomorphism. -/
theorem zeroDifferential_isIso_of_quasiIso {V W : ℤ → ModuleCat.{u} k}
    (f : zeroDifferentialComplex V ⟶ zeroDifferentialComplex W) [QuasiIso f] : IsIso f := by
  letI : ∀ i, IsIso (f.f i) := fun i => by
    have h : f.f i = (zeroDifferentialHomologyIso V i).inv ≫
        homologyMap f i ≫ (zeroDifferentialHomologyIso W i).hom := by
      rw [zeroDifferentialHomologyIso_naturality, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components f

local notation "KQ" => HomotopyCategory.quotient (ModuleCat k) c

/-- Every field quasi-isomorphism already becomes invertible in the homotopy category. -/
theorem fieldQuasiIso_homotopyCategory_isIso {K L : Ch} (f : K ⟶ L) [QuasiIso f] :
    IsIso ((KQ).map f) := by
  let a := fieldCohomologyModelHomotopyEquiv K
  let b := fieldCohomologyModelHomotopyEquiv L
  let g := a.hom ≫ f ≫ b.inv
  letI : QuasiIso g := inferInstanceAs (QuasiIso (a.hom ≫ f ≫ b.inv))
  letI : IsIso g := zeroDifferential_isIso_of_quasiIso g
  let A := HomotopyCategory.isoOfHomotopyEquiv a
  let B := HomotopyCategory.isoOfHomotopyEquiv b
  have h : (KQ).map f = A.inv ≫ (KQ).map g ≫ B.hom := by
    have hg : (KQ).map g = A.hom ≫ (KQ).map f ≫ B.inv := by
      change (KQ).map (a.hom ≫ f ≫ b.inv) = _
      rw [Functor.map_comp, Functor.map_comp]
      rfl
    rw [hg, assoc, assoc, B.inv_hom_id, comp_id, ← assoc, A.inv_hom_id, id_comp]
  rw [h]
  infer_instance

/-- The homotopy equivalence can be chosen with the original quasi-isomorphism
as its forward chain map. -/
noncomputable def fieldQuasiIsoHomotopyEquiv {K L : Ch} (f : K ⟶ L) [QuasiIso f] :
    HomotopyEquiv K L := by
  letI := fieldQuasiIso_homotopyCategory_isIso f
  let e := asIso ((KQ).map f)
  let g := Quot.out e.inv
  refine
    { hom := f
      inv := g
      homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _ ?_
      homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _ ?_ }
  · rw [(KQ).map_comp, (KQ).map_id K]
    change e.hom ≫ (KQ).map (Quot.out e.inv) = _
    rw [HomotopyCategory.quotient_map_out, Iso.hom_inv_id]
  · rw [(KQ).map_comp, (KQ).map_id L]
    change (KQ).map (Quot.out e.inv) ≫ e.hom = _
    rw [HomotopyCategory.quotient_map_out, Iso.inv_hom_id]
    rfl

@[simp]
theorem fieldQuasiIsoHomotopyEquiv_hom {K L : Ch} (f : K ⟶ L) [QuasiIso f] :
    (fieldQuasiIsoHomotopyEquiv f).hom = f := rfl

/-- On the field homotopy category the class of quasi-isomorphisms consists of isomorphisms. -/
theorem fieldHomotopyQuasiIso_le_isomorphisms :
    HomotopyCategory.quasiIso (ModuleCat.{u} k) c ≤ MorphismProperty.isomorphisms _ := by
  intro X Y f hf
  have hf' : HomotopyCategory.quasiIso (ModuleCat k) c ((KQ).map (Quot.out f)) := by
    simpa only [HomotopyCategory.quotient_map_out] using hf
  letI : QuasiIso (Quot.out f) := (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp hf'
  change IsIso f
  rw [← HomotopyCategory.quotient_map_out f]
  exact fieldQuasiIso_homotopyCategory_isIso (Quot.out f)

/-- The H⁰ functor of a full dg restriction is the identity on each quotient Hom. -/
theorem dgRestrictionHZero_map_eq {R : Type*} [CommRing R] {X Y : Type*}
    (D : DgModel R Y) (i : X → Y) {x y : (D.restrict i).HZero} (f : x ⟶ y) :
    (D.restrictInclusion i).hZero.map f = f := by
  refine Quotient.inductionOn f (fun a => ?_)
  rfl

/-- The split-field inclusion is an equivalence on H⁰. -/
noncomputable def splitFieldHZeroEquivalence :
    (splitFieldDgModel k).HZero ≌ (cochainDgModel (A := ModuleCat.{u} k) k).HZero := by
  let P := splitFieldDgInclusion k
  let D := cochainDgModel (A := ModuleCat.{u} k) k
  letI : P.hZero.Full := ⟨fun g => ⟨g, dgRestrictionHZero_map_eq D zeroDifferentialComplex g⟩⟩
  letI : P.hZero.Faithful := ⟨fun {x y} f g h => by
    change (D.restrictInclusion zeroDifferentialComplex).hZero.map f =
      (D.restrictInclusion zeroDifferentialComplex).hZero.map g at h
    rw [dgRestrictionHZero_map_eq, dgRestrictionHZero_map_eq] at h
    exact h⟩
  letI : P.hZero.EssSurj := (splitFieldDgInclusion_isQuasiEquivalence k).2
  letI : P.hZero.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact P.hZero.asEquivalence

section Derived

variable [HasDerivedCategory.{u} (ModuleCat.{u} k)]

local notation "Qh" => DerivedCategory.Qh (C := ModuleCat k)
local notation "Q" => DerivedCategory.Q (C := ModuleCat k)
local notation "D₀" => cochainDgModel (A := ModuleCat k) k

/-- The ordinary localization of the field homotopy category is an equivalence. -/
theorem fieldQh_isEquivalence : (Qh).IsEquivalence := by
  let W := HomotopyCategory.quasiIso (ModuleCat k) c
  letI : (𝟭 (HomotopyCategory (ModuleCat k) c)).IsLocalization W :=
    Functor.IsLocalization.for_id W fieldHomotopyQuasiIso_le_isomorphisms
  let E := Localization.uniq (𝟭 (HomotopyCategory (ModuleCat k) c)) Qh W
  let e : E.functor ≅ Qh :=
    E.functor.leftUnitor.symm ≪≫ Localization.compUniqFunctor _ _ _
  exact Functor.isEquivalence_of_iso e

/-- H⁰ of the ambient field dg category presents the ordinary derived category. -/
noncomputable def fieldDgHZeroDerivedEquivalence :
    (D₀).HZero ≌ DerivedCategory (ModuleCat k) := by
  letI := fieldQh_isEquivalence (k := k)
  exact (cochainHZeroEquivalence (A := ModuleCat k) k).trans (Qh).asEquivalence

/-- The full dg category on split field complexes also presents the ordinary
derived category after taking H⁰. -/
noncomputable def splitFieldHZeroDerivedEquivalence :
    (splitFieldDgModel k).HZero ≌ DerivedCategory (ModuleCat k) :=
  (splitFieldHZeroEquivalence (k := k)).trans fieldDgHZeroDerivedEquivalence

/-- The chain-map quotient to H⁰, with composition induced by graded composition. -/
def fieldChainToDgHZero : Ch ⥤ (D₀).HZero where
  obj := (D₀).hZeroObj
  map f := (D₀).hZeroClass (cochainCycleOfHom k f)
  map_id K := rfl
  map_comp f g := by
    rw [← DgModel.hZeroClass_comp]
    exact congrArg ((D₀).hZeroClass)
      (Subtype.ext (dgCochainComp_ofHom k f g).symm)

/-- The H⁰ equivalence is compatible with the ordinary localization of chain maps. -/
noncomputable def fieldDgHZeroDerivedComparisonIso :
    fieldChainToDgHZero ⋙ (fieldDgHZeroDerivedEquivalence (k := k)).functor ≅ Q :=
  NatIso.ofComponents (fun K => (DerivedCategory.quotientCompQhIso (ModuleCat k)).app K)
    (fun f => by
      have h := (DerivedCategory.quotientCompQhIso (ModuleCat k)).hom.naturality f
      change (Qh).map ((cochainHZeroComparison k).map ((D₀).hZeroClass (cochainCycleOfHom k f))) ≫ _ =
        _ ≫ (Q).map f
      rw [cochainHZeroComparison_map_ofHom]
      exact h)

end Derived

end GLCFoundations
