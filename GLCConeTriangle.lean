import GLCConeTrack
import GLCThickSquare

/-! # Coherent cone triangles and their paths under postcomposition -/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex CochainComplex.HomComplex AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.ConeTrack
open AlexanderWhitney CoherentNerve MappingFiber

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] {F G T : CochainComplex A ℤ}

theorem post_read (u : G ⟶ T) (s : (mappingModule k F G) _⦋1⦌) :
    letI := mappingSimplicialCategory (A := A) k
    (simplexRead k F T 1).hom (Three.post u s) =
      ((simplexRead k F G 1).hom s).comp (Cochain.ofHom u) (add_zero _) := by
  letI := mappingSimplicialCategory (A := A) k
  let x := (vertexHomEquiv k G T).symm u
  have e : (eHomEquiv SSet u).app (op ⦋1⦌) PUnit.unit =
      ((mappingModule k G T).σ 0).hom x :=
    (congrFun ((eHomEquiv SSet u).naturality (SimplexCategory.σ (0 : Fin 1)).op) PUnit.unit).trans
      (congrArg ((mappingModule k G T).σ 0).hom (mappingUnitEquiv_vertex k G T u))
  have h : Three.post u s =
      composeSimplex k F G T (((mappingModule k G T).σ 0).hom x) s := by
    rw [Three.post, e]
    exact mappingSSetEnrichment_comp k F G T s _
  have hd : ((mappingModule k G T).δ 1).hom (((mappingModule k G T).σ 0).hom x) = x :=
    congrArg (fun m => ModuleCat.Hom.hom m x) ((mappingModule k G T).δ_comp_σ_succ (i := (0 : Fin 1)))
  rw [h, composeSimplex_read, sumCuts_left, sumCuts_zero]
  have ef : front (show 0+1 = 1 from rfl) = SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  have eb : back (show 0+1 = 1 from rfl) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have ei : front (show 1+0 = 1 from rfl) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  rw [ef, eb, ei, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, ModuleCat.hom_id, LinearMap.id_apply, LinearMap.id_apply,
    simplexRead_degenerate, Cochain.comp_zero, add_zero, simplexRead_vertex]
  erw [hd, LinearEquiv.apply_symm_apply]

variable (f : F ⟶ G) [HasHomotopyCofiber f]

/-- The actual Moore edge of the canonical degree −1 inclusion. -/
def conePath := cochainEdge k F (mappingCone f) (mappingCone.inl f)

theorem conePath_src :
    ((mappingModule k F (mappingCone f)).δ 1).hom (conePath k f) = 0 := by
  let X := mappingModule k F (mappingCone f)
  have h : includeN X 1 ≫ X.δ 1 = 0 :=
    DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := X) 0 0 (by decide)
  rw [conePath, cochainEdge, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, h]
  rfl

theorem conePath_read :
    (simplexRead k F (mappingCone f) 1).hom (conePath k f) = mappingCone.inl f :=
  simplexRead_cochainEdge _ _ _ _

theorem assigned_id :
    assigned k (mappingCone f) f (𝟙 _) = conePath k f := by
  apply edge_ext
  · rw [conePath_src, (assigned_faces _ _ _ _).1]
  · rw [assigned_read, conePath_read, Cochain.comp_id]

theorem conePath_tgt :
    ((mappingModule k F (mappingCone f)).δ 0).hom (conePath k f) =
      (vertexHomEquiv k _ _).symm (f ≫ mappingCone.inr f) := by
  rw [← assigned_id, (assigned_faces _ _ _ _).2, Category.comp_id]

/-- Whiskering the chosen edge by a chain map gives exactly the path
in the endpoint comparison, with equality in simplex degree one. -/
theorem post_conePath (u : mappingCone f ⟶ T) :
    letI := mappingSimplicialCategory (A := A) k
    Three.post u (conePath k f) = assigned k T f u := by
  letI := mappingSimplicialCategory (A := A) k
  apply edge_ext k T
  · have e : (sHom F (mappingCone f)).δ 1 (conePath k f) =
        homEquiv' _ _ (0 : F ⟶ mappingCone f) := by
      rw [mappingSimplicialCategory_vertex k, map_zero]
      exact conePath_src k f
    have h := Three.post_end u (conePath k f) 1 _ e
    rw [zero_comp, mappingSimplicialCategory_vertex k, map_zero] at h
    exact h.trans (assigned_faces k T f u).1.symm
  · rw [post_read, conePath_read, assigned_read]

private theorem target_eq :
    letI := mappingSimplicialCategory (A := A) k
    (sHom _ _).δ 0 (conePath k f) = homEquiv' _ _ (f ≫ mappingCone.inr f) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [mappingSimplicialCategory_vertex k]
  exact conePath_tgt k f

/-- The coherent 2-simplex in the actual mapping nerve, with long edge zero. -/
def coneTriangle : (mappingNerve (A := A) k) _⦋2⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath f (mappingCone.inr f) (conePath k f) (target_eq k f)

theorem coneTriangle_faces :
    letI := mappingSimplicialCategory (A := A) k
    (mappingNerve k).δ 2 (coneTriangle k f) = edge f ∧
    (mappingNerve k).δ 0 (coneTriangle k f) = edge (mappingCone.inr f) ∧
    (mappingNerve k).δ 1 (coneTriangle k f) = edge (0 : F ⟶ mappingCone f) := by
  letI := mappingSimplicialCategory (A := A) k
  apply withPath_faces f (mappingCone.inr f) (conePath k f) (target_eq k f)
  rw [mappingSimplicialCategory_vertex k, map_zero]
  exact conePath_src k f

theorem coneTriangle_path :
    letI := mappingSimplicialCategory (A := A) k
    trianglePath (C := CochainComplex A ℤ) (coneTriangle k f) = conePath k f := by
  letI := mappingSimplicialCategory (A := A) k
  exact trianglePath_withPath f (mappingCone.inr f) (conePath k f) (target_eq k f)

/-- The endpoint comparison on the vertex u restricts it along the cone
inclusion and records precisely the whiskered path of the coherent triangle. -/
theorem endpoint_at_vertex (u : mappingCone f ⟶ T) :
    letI := mappingSimplicialCategory (A := A) k
    let x := (vertexHomEquiv k _ _).symm u
    (endpointComparison k T f ≫ pullback.fst _ _).app (op ⦋0⦌) x =
        (vertexHomEquiv k _ _).symm (mappingCone.inr f ≫ u) ∧
      Three.post u (trianglePath (C := CochainComplex A ℤ) (coneTriangle k f)) =
        assigned k T f u := by
  letI := mappingSimplicialCategory (A := A) k
  constructor
  · rw [endpointComparison_fst]
    exact restrict_vertex k T (mappingCone.inr f) u
  · rw [coneTriangle_path, post_conePath]

end GLCFoundations.ConeTrack
