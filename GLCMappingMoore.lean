import GLCMappingSimplicialTests
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Vertices and based edges of simplicial mapping modules

Use the actual faces of a simplicial module to describe normalized homology
in degrees zero and one. The comparisons are algebraic. They make no claim
about homotopy groups of a simplicial set.
-/

open CategoryTheory Limits Simplicial
open AlgebraicTopology NormalizedMooreComplex

set_option warningAsError true

noncomputable section

universe u

namespace GLCFoundations.Moore

variable {k : Type u} [Field k] (X : SimplicialObject (ModuleCat.{u} k))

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

private def vertices : cycles X 0 ≃ₗ[k] X _⦋0⦌ := by
  let f : cycles X 0 →ₗ[k] X _⦋0⦌ := (inc X 0).hom.comp (cycles X 0).subtype
  apply LinearEquiv.ofBijective f
  constructor
  · exact fun _ _ h => Subtype.ext (inc_injective X 0 h)
  · intro x
    have hi : IsIso (inc X 0) := inferInstanceAs (IsIso (⊤ : Subobject (X _⦋0⦌)).arrow)
    obtain ⟨z, hz⟩ := (asIso (inc X 0)).toLinearEquiv.surjective x
    refine ⟨⟨z, ?_⟩, hz⟩
    change (((chains X).d 0 0).hom z) = 0
    rw [(chains X).shape 0 0 (by decide)]
    rfl

/-- Every vertex represents a normalized degree-zero homology class. -/
def vertexClass : X _⦋0⦌ →ₗ[k] (Abelian.DoldKan.N.obj X).homology 0 :=
  (project X 0).comp (vertices X).symm.toLinearMap

theorem vertexClass_surjective : Function.Surjective (vertexClass X) :=
  (project_surjective X 0).comp (vertices X).symm.surjective

/-- A difference of vertices is a Moore boundary exactly when it is the
zeroth face of an edge with first face zero. -/
theorem vertexClass_eq_iff (x y : X _⦋0⦌) :
    vertexClass X x = vertexClass X y ↔
      ∃ e : X _⦋1⦌, (X.δ 1).hom e = 0 ∧ (X.δ 0).hom e = x - y := by
  change project X 0 ((vertices X).symm x) = project X 0 ((vertices X).symm y) ↔ _
  rw [project_eq_iff]
  change (∃ e : X _⦋1⦌, (∀ i : Fin 1, (X.δ i.succ).hom e = 0) ∧
    (X.δ 0).hom e = vertices X ((vertices X).symm x) - vertices X ((vertices X).symm y)) ↔ _
  simp only [LinearEquiv.apply_symm_apply, Fin.forall_fin_one, Fin.succ_zero_eq_one]

/-- In degree zero the normalized complex contains all vertices. -/
def vertexIso : (Abelian.DoldKan.N.obj X).X 0 ≅ X _⦋0⦌ :=
  asIso (⊤ : Subobject (X _⦋0⦌)).arrow

theorem vertexIso_naturality {Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y) :
    (Abelian.DoldKan.N.map f).f 0 ≫ (vertexIso Y).hom =
      (vertexIso X).hom ≫ f.app (Opposite.op (SimplexCategory.mk 0)) := by
  exact Subobject.factorThru_arrow (objX Y 0) ((objX X 0).arrow ≫ f.app _)
    (Subobject.top_factors _)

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

private theorem vertexClass_iCycles (a : (chains X).cycles 0) :
    vertexClass X ((vertexIso X).hom.hom (((chains X).iCycles 0).hom a)) =
      ((chains X).homologyπ 0).hom a := by
  rw [← cycleIso_val]
  change project X 0 ((vertices X).symm (vertices X ((cycleIso X 0).hom.hom a))) = _
  rw [LinearEquiv.symm_apply_apply, project_cycleIso]

/-- The explicit vertex class commutes with maps of simplicial modules. -/
theorem vertexClass_naturality {Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y)
    (x : X _⦋0⦌) :
    (HomologicalComplex.homologyMap (Abelian.DoldKan.N.map f) 0).hom (vertexClass X x) =
      vertexClass Y ((f.app (Opposite.op (SimplexCategory.mk 0))).hom x) := by
  let e := (chains X).iCyclesIso 0 0 ChainComplex.next_nat_zero
    ((chains X).shape 0 0 (by decide)) ≪≫ vertexIso X
  obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
  let g := Abelian.DoldKan.N.map f
  change (HomologicalComplex.homologyMap g 0).hom
    (vertexClass X ((vertexIso X).hom.hom (((chains X).iCycles 0).hom a))) =
      vertexClass Y (((chains X).iCycles 0 ≫ (vertexIso X).hom ≫ f.app _).hom a)
  rw [vertexClass_iCycles, ← vertexIso_naturality, ← Category.assoc,
    ← HomologicalComplex.cyclesMap_i, Category.assoc]
  change ((chains X).homologyπ 0 ≫ HomologicalComplex.homologyMap g 0).hom a =
    vertexClass Y ((vertexIso Y).hom.hom (((chains Y).iCycles 0).hom
      ((HomologicalComplex.cyclesMap g 0).hom a)))
  rw [HomologicalComplex.homologyπ_naturality, vertexClass_iCycles]
  rfl

theorem vertexClass_eq_iff_d (x y : (Abelian.DoldKan.N.obj X).X 0) :
    vertexClass X ((vertexIso X).hom.hom x) = vertexClass X ((vertexIso X).hom.hom y) ↔
      ∃ a : (Abelian.DoldKan.N.obj X).X 1,
        ((Abelian.DoldKan.N.obj X).d 1 0).hom a = x - y := by
  rw [vertexClass_eq_iff]
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨a, rfl⟩ := lift_simplex X 0 t (Fin.forall_fin_one.mpr ht)
    refine ⟨a, inc_injective X 0 ?_⟩
    rw [first_face X 0, map_sub]
    exact he
  · rintro ⟨a, ha⟩
    refine ⟨(inc X 1).hom a, higher_face X 0 a 0, ?_⟩
    rw [← first_face X 0, ha, map_sub]
    rfl

/-- Edges with both endpoints equal to the zero vertex. -/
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

/-- A simplicial map acts on based edges by its actual degree-one component. -/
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

/-- The difference of two based edges is a Moore boundary precisely when
it is the zeroth face of a triangle whose other two faces vanish. -/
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

/-- Adding a degenerate edge changes the boundary test to the existence
of an edge from y to x. -/
theorem vertexClass_eq_iff_edge (x y : X _⦋0⦌) :
    vertexClass X x = vertexClass X y ↔
      ∃ e : X _⦋1⦌, (X.δ 1).hom e = y ∧ (X.δ 0).hom e = x := by
  rw [vertexClass_eq_iff]
  constructor
  · rintro ⟨e, h₁, h₀⟩
    refine ⟨e + (X.σ 0).hom y, ?_, ?_⟩
    · rw [map_add, h₁, face_one_degenerate, zero_add]
    · rw [map_add, h₀, face_zero_degenerate, sub_add_cancel]
  · rintro ⟨e, h₁, h₀⟩
    refine ⟨e - (X.σ 0).hom y, ?_, ?_⟩
    · rw [map_sub, h₁, face_one_degenerate, sub_self]
    · rw [map_sub, h₀, face_zero_degenerate]

/-- For based edges the same change of representative gives a triangle
with prescribed faces x, y and zero. -/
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

end GLCFoundations.Moore

namespace GLCFoundations

open Moore

variable (k : Type u) [Field k]

/-- The simplicial module whose normalization is `normalizedFieldMapping k`. -/
abbrev fieldMappingSimplices : SimplicialObject (ModuleCat.{u} k) :=
  (boundedFieldSimplicialMapping k).obj
    (Opposite.op (boundedFieldSingle k 0), boundedFieldSingle k (-1))

/-- The vanishing of H₀ makes every vertex a Moore boundary. -/
theorem fieldMapping_vertex_boundary (x : (fieldMappingSimplices k) _⦋0⦌) :
    ∃ e : (fieldMappingSimplices k) _⦋1⦌,
      ((fieldMappingSimplices k).δ 1).hom e = 0 ∧ ((fieldMappingSimplices k).δ 0).hom e = x := by
  have h := normalizedFieldMapping_isZero_H0 k
  have he := h.eq_of_src (𝟙 ((normalizedFieldMapping k).homology 0)) 0
  have hz : ∀ a : (normalizedFieldMapping k).homology 0, a = 0 :=
    fun a => congrArg (fun f => ModuleCat.Hom.hom f a) he
  have eq : vertexClass (fieldMappingSimplices k) x = vertexClass (fieldMappingSimplices k) 0 :=
    (hz _).trans (hz _).symm
  simpa only [sub_zero] using (vertexClass_eq_iff _ _ _).mp eq

/-- Classify actual based edges by a scalar, via the computed H₁. -/
def fieldMappingEdgeScalar : basedEdges (fieldMappingSimplices k) →ₗ[k] k :=
  (normalizedFieldMappingH1Iso k).hom.hom.comp (edgeClass (fieldMappingSimplices k))

theorem fieldMappingEdgeScalar_surjective : Function.Surjective (fieldMappingEdgeScalar k) :=
  (normalizedFieldMappingH1Iso k).toLinearEquiv.surjective.comp
    (edgeClass_surjective (fieldMappingSimplices k))

theorem fieldMappingEdgeScalar_eq_iff (x y : basedEdges (fieldMappingSimplices k)) :
    fieldMappingEdgeScalar k x = fieldMappingEdgeScalar k y ↔
      ∃ t : (fieldMappingSimplices k) _⦋2⦌,
        ((fieldMappingSimplices k).δ 1).hom t = 0 ∧
        ((fieldMappingSimplices k).δ 2).hom t = 0 ∧
        ((fieldMappingSimplices k).δ 0).hom t = x.val - y.val :=
  (normalizedFieldMappingH1Iso k).toLinearEquiv.injective.eq_iff.trans (edgeClass_eq_iff _ x y)

/-- A based edge representing the original negative-degree witness
cannot be the zeroth face of a normalized triangle. -/
theorem fieldMapping_exists_nonboundary_edge :
    ∃ e : basedEdges (fieldMappingSimplices k),
      edgeClass (fieldMappingSimplices k) e = normalizedFieldMappingClass k ∧
      ¬ ∃ t : (fieldMappingSimplices k) _⦋2⦌,
        ((fieldMappingSimplices k).δ 1).hom t = 0 ∧
        ((fieldMappingSimplices k).δ 2).hom t = 0 ∧
        ((fieldMappingSimplices k).δ 0).hom t = e.val := by
  obtain ⟨e, he⟩ := edgeClass_surjective (fieldMappingSimplices k) (normalizedFieldMappingClass k)
  refine ⟨e, he, ?_⟩
  intro ht
  apply normalizedFieldMappingClass_ne_zero k
  rw [← he, ← map_zero (edgeClass (fieldMappingSimplices k)), edgeClass_eq_iff]
  simpa only [Submodule.coe_zero, sub_zero] using ht

/-- Map out of the degree-zero field into the identity complex in degrees 0 and 1. -/
abbrev diskMappingSimplices : SimplicialObject (ModuleCat.{u} k) :=
  (simplicialMapping k).obj (Opposite.op (unitComplex k), identityDisk k)

/-- The good truncation test also applies to the actual mapping module. -/
theorem diskMapping_normalization_isZero :
    IsZero (Abelian.DoldKan.N.obj (diskMappingSimplices k)) :=
  (identityDisk_goodTruncation_isZero k).of_iso
    ((simplicialMappingNormalization k).app (Opposite.op (unitComplex k), identityDisk k) ≪≫
      (ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{u} k)).mapIso
        (evalUnitIso k (identityDisk k)))

end GLCFoundations

namespace GLCFoundations.Moore

variable {k : Type u} [Field k] {X Y : SimplicialObject (ModuleCat.{u} k)}

/-- Positive Moore surjectivity lifts simplices whose positive faces vanish. -/
theorem lift_normalized (p : X ⟶ Y) (n : ℕ)
    (hp : Function.Surjective ((Abelian.DoldKan.N.map p).f (n + 1)).hom)
    (y : Y _⦋n + 1⦌) (hy : ∀ i : Fin (n + 1), (Y.δ i.succ).hom y = 0) :
    ∃ x : X _⦋n + 1⦌, (p.app (Opposite.op ⦋n + 1⦌)).hom x = y ∧
      ∀ i : Fin (n + 1), (X.δ i.succ).hom x = 0 := by
  obtain ⟨b, rfl⟩ := lift_simplex Y n y hy
  obtain ⟨a, rfl⟩ := hp b
  refine ⟨(inc X _).hom a, ?_, higher_face X n a⟩
  have h : (Abelian.DoldKan.N.map p).f (n + 1) ≫ inc Y (n + 1) =
      inc X (n + 1) ≫ p.app (Opposite.op ⦋n + 1⦌) := by
    change (NormalizedMooreComplex.map p).f _ ≫ _ = _
    simp only [NormalizedMooreComplex.map_f, inc, Subobject.factorThru_arrow]
  exact congrArg (fun f => ModuleCat.Hom.hom f a) h.symm

/-- Acyclicity fills a prescribed zeroth face when all its faces vanish.
At degree zero the condition is empty. -/
theorem fill_cycle (X : SimplicialObject (ModuleCat.{u} k))
    (h : (Abelian.DoldKan.N.obj X).Acyclic) (n : ℕ) (x : X _⦋n⦌)
    (hx : ∀ m : ℕ, ∀ e : n = m + 1, ∀ j : Fin (m + 2),
      (X.δ j).hom (e ▸ x) = 0) :
    ∃ y : X _⦋n + 1⦌, (X.δ 0).hom y = x ∧
      ∀ i : Fin (n + 1), (X.δ i.succ).hom y = 0 := by
  have hz : ∃ a : (chains X).X n, (inc X n).hom a = x ∧
      ((chains X).d n n.pred).hom a = 0 := by
    cases n with
    | zero =>
      obtain ⟨a, ha⟩ := (vertexIso X).toLinearEquiv.surjective x
      exact ⟨a, ha, by rw [(chains X).shape 0 (Nat.pred 0) (by decide)]; rfl⟩
    | succ m =>
      obtain ⟨a, ha⟩ := lift_simplex X m x (fun i => hx m rfl i.succ)
      refine ⟨a, ha, inc_injective X m ?_⟩
      change (inc X m).hom (((chains X).d (m+1) m).hom a) = _
      rw [first_face, ha, map_zero]
      exact hx m rfl 0
  obtain ⟨a, ha, hz⟩ := hz
  have he : (short X n).Exact :=
    ((chains X).exactAt_iff' (n + 1) n n.pred (ChainComplex.prev ℕ n)
      (show (ComplexShape.down ℕ).next n = n.pred by
        cases n with
        | zero => exact ChainComplex.next_nat_zero
        | succ i => exact ChainComplex.next_nat_succ i)).mp (h n)
  obtain ⟨b, hb⟩ := (short X n).moduleCat_exact_iff.mp he a hz
  refine ⟨(inc X _).hom b, ?_, higher_face X n b⟩
  change ((chains X).d (n + 1) n).hom b = a at hb
  rw [← first_face, hb, ha]

end GLCFoundations.Moore
