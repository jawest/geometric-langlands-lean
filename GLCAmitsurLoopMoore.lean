import GLCMappingSimplicial
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Span.Basic

/-! The degree-one part of GLCMappingMoore over a commutative ring.
The span construction and the short complex quotient do not require a field.
We need this version for integral simplicial modules. -/

open CategoryTheory Limits Simplicial
open AlgebraicTopology NormalizedMooreComplex

set_option warningAsError true

noncomputable section

universe u

namespace GLCAmitsurLoop

variable {k : Type u} [CommRing k] (X : SimplicialObject (ModuleCat.{u} k))

private abbrev chains := Abelian.DoldKan.N.obj X
private abbrev inc (n : ℕ) : (chains X).X n ⟶ X _⦋n⦌ := (objX X n).arrow

private theorem inc_injective (n : ℕ) : Function.Injective (inc X n).hom :=
  (ModuleCat.mono_iff_injective (objX X n).arrow).mp inferInstance

private theorem higher_face (n : ℕ) (x : (chains X).X (n + 1)) (i : Fin (n + 1)) :
    (X.δ i.succ).hom ((inc X (n + 1)).hom x) = 0 := by
  have h : (objX X (n + 1)).arrow ≫ X.δ i.succ = 0 := by
    rw [objX_add_one, ← Subobject.factorThru_arrow _ _
      (Subobject.finset_inf_arrow_factors Finset.univ _ i (Finset.mem_univ i)),
      Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

/-- Lift a simplex into the intersection of kernels using its span map. -/
private theorem lift_simplex (n : ℕ) (x : X _⦋n + 1⦌)
    (hx : ∀ i : Fin (n + 1), (X.δ i.succ).hom x = 0) :
    ∃ a : (chains X).X (n + 1), (inc X (n + 1)).hom a = x := by
  let f : ModuleCat.of k k ⟶ X _⦋n + 1⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have hf : (objX X (n + 1)).Factors f := by
    rw [objX_add_one, Subobject.finset_inf_factors]
    intro i _
    apply kernelSubobject_factors
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (X.δ i.succ).hom (r • x) = 0
    rw [map_smul, hx, smul_zero]
  refine ⟨((objX X (n + 1)).factorThru f hf).hom 1, ?_⟩
  change ((objX X (n + 1)).factorThru f hf ≫ (objX X (n + 1)).arrow).hom 1 = x
  rw [Subobject.factorThru_arrow]
  exact LinearMap.toSpanSingleton_one k _ x

private theorem first_face (n : ℕ) (x : (chains X).X (n + 1)) :
    (inc X n).hom (((chains X).d (n + 1) n).hom x) =
      (X.δ 0).hom ((inc X (n + 1)).hom x) := by
  have h : ((normalizedMooreComplex _).obj X).d (n + 1) n ≫ (objX X n).arrow =
      (objX X (n + 1)).arrow ≫ X.δ 0 := by
    rw [normalizedMooreComplex_objD]
    cases n <;> simp [objD, objX]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

private abbrev short (n : ℕ) := (chains X).sc' (n + 1) n n.pred
private abbrev cycles (n : ℕ) := LinearMap.ker (short X n).g.hom

private def comparison (n : ℕ) :
    (chains X).homology n ≅ (short X n).moduleCatHomology :=
  (chains X).homologyIsoSc' (n + 1) n n.pred (ChainComplex.prev ℕ n)
    (by cases n with
        | zero => exact ChainComplex.next_nat_zero
        | succ i => exact ChainComplex.next_nat_succ i) ≪≫
    (short X n).moduleCatHomologyIso

private def project (n : ℕ) : cycles X n →ₗ[k] (chains X).homology n :=
  (comparison X n).inv.hom.comp (short X n).moduleCatHomologyπ.hom

private theorem project_surjective (n : ℕ) : Function.Surjective (project X n) :=
  (comparison X n).symm.toLinearEquiv.surjective.comp
    (LinearMap.range (short X n).moduleCatToCycles).mkQ_surjective

private theorem project_eq_iff (n : ℕ) (x y : cycles X n) :
    project X n x = project X n y ↔
      ∃ t : X _⦋n + 1⦌, (∀ i : Fin (n + 1), (X.δ i.succ).hom t = 0) ∧
        (X.δ 0).hom t = (inc X n).hom x.val - (inc X n).hom y.val := by
  change (comparison X n).symm.toLinearEquiv (Submodule.Quotient.mk x) =
    (comparison X n).symm.toLinearEquiv (Submodule.Quotient.mk y) ↔ _
  rw [(comparison X n).symm.toLinearEquiv.injective.eq_iff, Submodule.Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(inc X (n + 1)).hom a, higher_face X n a, ?_⟩
    rw [← first_face, ← map_sub]
    exact congrArg (inc X n).hom (congrArg Subtype.val ha)
  · rintro ⟨t, ht, he⟩
    obtain ⟨a, rfl⟩ := lift_simplex X n t ht
    refine ⟨a, Subtype.ext (inc_injective X n ?_)⟩
    change (inc X n).hom (((chains X).d (n + 1) n).hom a) =
      (inc X n).hom (x.val - y.val)
    rw [first_face, map_sub, he]

def basedEdges : Submodule k (X _⦋1⦌) :=
  LinearMap.ker (X.δ (0 : Fin 2)).hom ⊓ LinearMap.ker (X.δ (1 : Fin 2)).hom

private def edges : cycles X 1 ≃ₗ[k] basedEdges X := by
  let f : cycles X 1 →ₗ[k] X _⦋1⦌ := (inc X 1).hom.comp (cycles X 1).subtype
  have hf (x : cycles X 1) : f x ∈ basedEdges X := by
    refine ⟨?_, higher_face X 0 x.val 0⟩
    change (X.δ 0).hom ((inc X 1).hom x.val) = 0
    have hx : ((chains X).d 1 0).hom x.val = 0 := x.property
    rw [← first_face X 0, hx, map_zero]
  apply LinearEquiv.ofBijective (f.codRestrict _ hf)
  constructor
  · exact fun _ _ h => Subtype.ext (inc_injective X 1 (congrArg Subtype.val h))
  · rintro ⟨e, h₀, h₁⟩
    obtain ⟨a, ha⟩ := lift_simplex X 0 e (fun i => by
      have hi : i = 0 := by omega
      subst i
      exact h₁)
    refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
    change ((chains X).d 1 0).hom a = 0
    apply inc_injective X 0
    rw [first_face X 0, ha, map_zero]
    exact h₀

/-- A based edge represents a normalized degree-one homology class. -/
def edgeClass : basedEdges X →ₗ[k] (Abelian.DoldKan.N.obj X).homology 1 :=
  (project X 1).comp (edges X).symm.toLinearMap

theorem edgeClass_surjective : Function.Surjective (edgeClass X) :=
  (project_surjective X 1).comp (edges X).symm.surjective
theorem edgeClass_eq_iff (x y : basedEdges X) :
    edgeClass X x = edgeClass X y ↔
      ∃ t : X _⦋2⦌, (X.δ 1).hom t = 0 ∧ (X.δ 2).hom t = 0 ∧ (X.δ 0).hom t = x.val - y.val := by
  change project X 1 ((edges X).symm x) = project X 1 ((edges X).symm y) ↔ _
  rw [project_eq_iff]
  change (∃ t : X _⦋2⦌, (∀ i : Fin 2, (X.δ i.succ).hom t = 0) ∧
    (X.δ 0).hom t = (edges X ((edges X).symm x)).val - (edges X ((edges X).symm y)).val) ↔ _
  simp only [LinearEquiv.apply_symm_apply, Fin.forall_fin_two, and_assoc]
  rfl

private theorem face_zero_degenerate (n : ℕ) (x : X _⦋n⦌) :
    (X.δ (0 : Fin (n + 2))).hom ((X.σ 0).hom x) = x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (X.δ_comp_σ_self (i := (0 : Fin (n + 1))))

private theorem face_one_degenerate (n : ℕ) (x : X _⦋n⦌) :
    (X.δ (1 : Fin (n + 2))).hom ((X.σ 0).hom x) = x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (X.δ_comp_σ_succ (i := (0 : Fin (n + 1))))


/-- Equality of classes is witnessed by one actual based triangle. -/
theorem edgeClass_eq_iff_triangle (x y : basedEdges X) :
    edgeClass X x = edgeClass X y ↔
      ∃ t : X _⦋2⦌, (X.δ 0).hom t = x.val ∧ (X.δ 1).hom t = y.val ∧ (X.δ 2).hom t = 0 := by
  have hy : (X.δ (2 : Fin 3)).hom ((X.σ 0).hom y.val) = 0 := by
    change (X.σ (0 : Fin 2) ≫ X.δ 2).hom y.val = 0
    have h : X.σ (0 : Fin 2) ≫ X.δ 2 = X.δ (1 : Fin 2) ≫ X.σ 0 :=
      X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
    rw [h]
    change (X.σ 0).hom ((X.δ 1).hom y.val) = 0
    rw [show (X.δ 1).hom y.val = 0 from y.property.2, map_zero]
  rw [edgeClass_eq_iff]
  constructor
  · rintro ⟨t, h₁, h₂, h₀⟩
    refine ⟨t + (X.σ 0).hom y.val, ?_, ?_, ?_⟩
    · rw [map_add, h₀, face_zero_degenerate, sub_add_cancel]
    · rw [map_add, h₁, face_one_degenerate, zero_add]
    · rw [map_add, h₂, hy, zero_add]
  · rintro ⟨t, h₀, h₁, h₂⟩
    refine ⟨t - (X.σ 0).hom y.val, ?_, ?_, ?_⟩
    · rw [map_sub, h₁, face_one_degenerate, sub_self]
    · rw [map_sub, h₂, hy, sub_zero]
    · rw [map_sub, h₀, face_zero_degenerate]


private def cycleIso (n : ℕ) :
    (chains X).cycles n ≅ ModuleCat.of k (cycles X n) :=
  (chains X).cyclesIsoSc' (n + 1) n n.pred (ChainComplex.prev ℕ n)
    (by cases n with
        | zero => exact ChainComplex.next_nat_zero
        | succ i => exact ChainComplex.next_nat_succ i) ≪≫
    (short X n).moduleCatCyclesIso

private theorem cycleIso_val (n : ℕ) (a : (chains X).cycles n) :
    ((cycleIso X n).hom.hom a).val = ((chains X).iCycles n).hom a := by
  have hi : (cycleIso X n).hom ≫ ModuleCat.ofHom (cycles X n).subtype =
      (chains X).iCycles n := by
    dsimp only [cycleIso, Iso.trans_hom, cycles]
    rw [Category.assoc, ShortComplex.moduleCatCyclesIso_hom_subtype]
    apply HomologicalComplex.cyclesIsoSc'_hom_iCycles
  exact congrArg (fun f => ModuleCat.Hom.hom f a) hi

private theorem project_cycleIso (n : ℕ) (a : (chains X).cycles n) :
    project X n ((cycleIso X n).hom.hom a) = ((chains X).homologyπ n).hom a := by
  have hp : (chains X).homologyπ n ≫ (comparison X n).hom =
      (cycleIso X n).hom ≫ (short X n).moduleCatHomologyπ := by
    dsimp only [cycleIso, comparison, Iso.trans_hom]
    rw [← Category.assoc, HomologicalComplex.π_homologyIsoSc'_hom,
      Category.assoc, ShortComplex.π_moduleCatCyclesIso_hom, Category.assoc]
  apply (comparison X n).toLinearEquiv.injective
  change (((cycleIso X n).hom ≫ (short X n).moduleCatHomologyπ ≫
    (comparison X n).inv ≫ (comparison X n).hom).hom a) =
      ((chains X).homologyπ n ≫ (comparison X n).hom).hom a
  rw [Iso.inv_hom_id, Category.comp_id, hp]

def mapBasedEdge {Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y) :
    basedEdges X →ₗ[k] basedEdges Y := by
  let m := (f.app (Opposite.op (SimplexCategory.mk 1))).hom.comp (basedEdges X).subtype
  refine m.codRestrict (basedEdges Y) (fun x => ?_)
  have h (i : Fin 2) (hi : (X.δ i).hom x.val = 0) : (Y.δ i).hom (m x) = 0 := by
    change (f.app _ ≫ Y.δ i).hom x.val = 0
    rw [← SimplicialObject.δ_naturality]
    change (f.app _).hom ((X.δ i).hom x.val) = 0
    rw [hi, map_zero]
  exact ⟨h 0 x.property.1, h 1 x.property.2⟩

/-- Passing to normalized H₁ commutes with mapping an actual based edge. -/
theorem edgeClass_naturality {Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y)
    (x : basedEdges X) :
    (HomologicalComplex.homologyMap (Abelian.DoldKan.N.map f) 1).hom (edgeClass X x) =
      edgeClass Y (mapBasedEdge X f x) := by
  let g := Abelian.DoldKan.N.map f
  have hi : g.f 1 ≫ inc Y 1 = inc X 1 ≫ f.app (Opposite.op (SimplexCategory.mk 1)) := by
    change (NormalizedMooreComplex.map f).f 1 ≫ _ = _
    rw [NormalizedMooreComplex.map_f, Subobject.factorThru_arrow]
  obtain ⟨x, rfl⟩ := (edges X).surjective x
  obtain ⟨a, rfl⟩ := (cycleIso X 1).toLinearEquiv.surjective x
  let b := (HomologicalComplex.cyclesMap g 1).hom a
  have hm : mapBasedEdge X f (edges X ((cycleIso X 1).hom.hom a)) =
      edges Y ((cycleIso Y 1).hom.hom b) := by
    apply Subtype.ext
    change (inc X 1 ≫ f.app _).hom ((cycleIso X 1).hom.hom a).val =
      (inc Y 1).hom ((cycleIso Y 1).hom.hom b).val
    rw [cycleIso_val, cycleIso_val, ← hi]
    change ((chains X).iCycles 1 ≫ g.f 1 ≫ inc Y 1).hom a =
      (HomologicalComplex.cyclesMap g 1 ≫ (chains Y).iCycles 1 ≫ inc Y 1).hom a
    rw [HomologicalComplex.cyclesMap_i_assoc]
  change (HomologicalComplex.homologyMap g 1).hom
    (edgeClass X (edges X ((cycleIso X 1).hom.hom a))) =
      edgeClass Y (mapBasedEdge X f (edges X ((cycleIso X 1).hom.hom a)))
  rw [hm]
  simp only [edgeClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [project_cycleIso X 1 a, project_cycleIso Y 1 b]
  exact congrArg (fun m => ModuleCat.Hom.hom m a)
    (HomologicalComplex.homologyπ_naturality g 1)

end GLCAmitsurLoop
