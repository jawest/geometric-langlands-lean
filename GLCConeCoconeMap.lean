import GLCConeCocone

/-!
# The map of simplicial sets induced by the coherent cocone

Whisker the path in the cone triangle by a variable simplex of maps
out of the cone. Its endpoints give a map to the endpoint-path fiber.
We compare this map with the contraction construction on vertices.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex CochainComplex.HomComplex AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.ConeTrack
open SimplicialModule AlexanderWhitney PathExtension MappingFiber TruncatedHom EndpointPath

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ}

section Restriction
variable (a : F ⟶ G)

private abbrev constMap (n : ℕ) : (mappingModule k F G) _⦋n⦌ :=
  (mappingUnitEquiv k F G a).app (op ⦋n⦌) PUnit.unit

private theorem const_natural {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    ((mappingModule k F G).map θ.op).hom (constMap k a n) = constMap k a m :=
  (congrFun ((mappingUnitEquiv k F G a).naturality θ.op) PUnit.unit).symm

private theorem const_zero :
    (simplexRead k F G 0).hom (constMap k a 0) = Cochain.ofHom a := by
  rw [simplexRead_vertex, constMap, mappingUnitEquiv_vertex, LinearEquiv.apply_symm_apply]

private theorem const_succ (n : ℕ) :
    (simplexRead k F G (n+1)).hom (constMap k a (n+1)) = 0 := by
  rw [← const_natural k a (SimplexCategory.σ (0 : Fin (n+1)))]
  exact simplexRead_degenerate k F G 0 _

private theorem read_comp {n : ℕ} (x : (mappingModule k G T) _⦋n⦌) :
    (simplexRead k F T n).hom (composeSimplex k F G T x (constMap k a n)) =
      (Cochain.ofHom a).comp ((simplexRead k G T n).hom x) (zero_add _) := by
  have e (i : ℕ) : front (add_zero i) = 𝟙 _ := by
    ext l
    simp [front, SimplexCategory.subinterval]
  rw [composeSimplex_read]
  simp only [const_natural]
  cases n with
  | zero =>
    rw [sumCuts_zero, e, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      LinearMap.id_apply, const_zero]
  | succ n =>
    rw [sumCuts_right, e, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      LinearMap.id_apply, const_zero]
    simp only [sumCuts, const_succ, Cochain.zero_comp, Finset.sum_const_zero, zero_add]

private theorem read_restrict (n : ℕ) :
    (restrict k T a).app (op ⦋n⦌) ≫ simplexRead k F T n =
    simplexRead k G T n ≫ (precompose (R := k) (G := T) a).f (-(n : ℤ)) := by
  let K := linearHomComplex k G T
  let L := linearHomComplex k F T
  let p := precompose (R := k) (G := T) a
  rw [restrict_eq]
  change (Abelian.DoldKan.Γ.map (ConnectiveFiber.tr.map p)).app _ ≫
    top (ConnectiveFiber.tr.obj L) n ≫ read L n =
    (top (ConnectiveFiber.tr.obj K) n ≫ read K n) ≫ p.f _
  rw [← Category.assoc, top_map, Category.assoc, ConnectiveFiber.read_map, Category.assoc]

/-- Precomposition in the simplicial category agrees with the original
contravariant mapping-module functor in every simplicial degree. -/
theorem precomposition :
    (λ_ (underlying (mappingModule k G T))).inv ≫
      (mappingUnitEquiv k F G a ▷ underlying (mappingModule k G T)) ≫
      (mappingSSetEnrichment k).comp F G T =
    underlyingMap (restrict k T a) := by
  let X := underlying (mappingModule k G T)
  let u : X ⟶ underlying (mappingModule k F T) :=
    (λ_ X).inv ≫ (mappingUnitEquiv k F G a ▷ X) ≫ (mappingSSetEnrichment k).comp F G T
  let b := underlyingMap (restrict k T a)
  have e : PathPrism.linear u = PathPrism.linear b := by
    apply simplexRead_ext
    intro n
    suffices (PathPrism.linear u).app (op ⦋n⦌) ≫ simplexRead k F T n =
        (PathPrism.linear b).app (op ⦋n⦌) ≫ simplexRead k F T n from
      fun x => congrArg (fun m => ModuleCat.Hom.hom m x) this
    apply ModuleCat.free_hom_ext
    intro x
    change (simplexRead k F T n).hom
      (ModuleCat.freeDesc (M := (mappingModule k F T) _⦋n⦌) (u.app _) (ModuleCat.freeMk x)) =
      (simplexRead k F T n).hom
      (ModuleCat.freeDesc (M := (mappingModule k F T) _⦋n⦌) (b.app _) (ModuleCat.freeMk x))
    rw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    change (simplexRead k F T n).hom
        (((mappingSSetEnrichment k).comp F G T).app (op ⦋n⦌) (constMap k a n, x)) =
      ((restrict k T a).app (op ⦋n⦌) ≫ simplexRead k F T n).hom x
    rw [mappingSSetEnrichment_comp, read_comp, read_restrict]
    rfl
  change u = b
  rw [← PathPrism.generators_linear u, ← PathPrism.generators_linear b, e]

end Restriction

variable (f : F ⟶ G) [HasHomotopyCofiber f]

private abbrev domain := underlying (mappingModule k (mappingCone f) T)

/-- Whisker the whole interval of the coherent triangle using enriched composition. -/
def whisker : domain k T f ⊗ I ⟶ underlying (mappingModule k F T) :=
  (show domain k T f ⊗ I ⟶ I ⊗ domain k T f from
    { app := fun _ x => (x.2, x.1)
      naturality := fun _ _ _ => rfl }) ≫
    ((SSet.yonedaEquiv (X := underlying (mappingModule k F (mappingCone f)))).symm
      (conePath k f) ▷ domain k T f) ≫ (mappingSSetEnrichment k).comp F (mappingCone f) T

private theorem time_map (j : SimplexCategoryᵒᵖ) (i : Fin 2) :
    (SSet.stdSimplex.const.{u} 1 i j).down =
      SimplexCategory.const j.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1-i) := by
  change (_ : j.unop ⟶ ⦋1⦌) = _
  ext l : 3
  fin_cases i <;> rfl

theorem whisker_start : endpoint (domain k T f) 0 ≫ whisker k T f = zeroOn _ _ := by
  apply NatTrans.ext
  funext j x
  let X := mappingModule k F (mappingCone f)
  have e : (underlying X).map (SSet.stdSimplex.const.{u} 1 0 j).down.op (conePath k f) =
      (0 : X.obj j) := by
    rw [time_map, op_comp, FunctorToTypes.map_comp_apply]
    change (X.map (SimplexCategory.const j.unop ⦋0⦌ 0).op).hom ((X.δ 1).hom (conePath k f)) = 0
    rw [conePath_src, map_zero]
  change ((mappingSSetEnrichment k).comp F (mappingCone f) T).app j
    ((underlying X).map (SSet.stdSimplex.const.{u} 1 0 j).down.op (conePath k f), x) = _
  rw [e]
  change composeSimplex k F (mappingCone f) T (n := j.unop.len) x 0 = 0
  rw [composeSimplex, TensorProduct.tmul_zero, map_zero]

theorem whisker_end :
    endpoint (domain k T f) 1 ≫ whisker k T f =
      underlyingMap (restrict k T (mappingCone.inr f)) ≫ underlyingMap (restrict k T f) := by
  have h : restrict k T (f ≫ mappingCone.inr f) =
      restrict k T (mappingCone.inr f) ≫ restrict k T f := by
    rw [restrict_eq, restrict_eq, restrict_eq, precompose_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
  trans underlyingMap (restrict k T (f ≫ mappingCone.inr f))
  · rw [← precomposition]
    apply NatTrans.ext
    funext j x
    let X := mappingModule k F (mappingCone f)
    have e : (underlying X).map (SSet.stdSimplex.const.{u} 1 1 j).down.op (conePath k f) =
        (mappingUnitEquiv k _ _ (f ≫ mappingCone.inr f)).app j PUnit.unit := by
      rw [time_map, op_comp, FunctorToTypes.map_comp_apply]
      change (X.map (SimplexCategory.const j.unop ⦋0⦌ 0).op).hom ((X.δ 0).hom (conePath k f)) = _
      rw [conePath_tgt]
      rfl
    exact congrArg (fun y => ((mappingSSetEnrichment k).comp F (mappingCone f) T).app j (y,x)) e
  · rw [h]
    rfl

/-- The map induced by the coherent cocone in all simplicial degrees. -/
def coconeMap : domain k T f ⟶ endpointFiber k T f :=
  toFiber _ (underlyingMap (restrict k T (mappingCone.inr f)))
    (pack _ (whisker k T f) (whisker_start k T f)) (by rw [pack_last, whisker_end])

theorem coconeMap_fst :
    coconeMap k T f ≫ pullback.fst _ _ = underlyingMap (restrict k T (mappingCone.inr f)) :=
  toFiber_fst _ _ _ _

theorem coconeMap_run : run ((coconeMap k T f ≫ pullback.snd _ _) ≫ incl (mappingModule k F T)) =
    whisker k T f := by
  rw [coconeMap, toFiber_snd, pack_incl, run_transpose]

/-- Equality of vertices in the pullback, including the complete
interval in the internal Hom, for each ordinary map out of the cone. -/
theorem coconeMap_vertex (u : mappingCone f ⟶ T) :
    mappingUnitEquiv k _ _ u ≫ coconeMap k T f =
      mappingUnitEquiv k _ _ u ≫ endpointComparison k T f := by
  letI := mappingSimplicialCategory (A := A) k
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, coconeMap_fst, endpointComparison_fst]
  · apply based_ext
    rw [Category.assoc, Category.assoc, ← Category.assoc (coconeMap _ _ _), run_pre,
      coconeMap_run]
    rw [Category.assoc, Category.assoc, ← Category.assoc (endpointComparison _ _ _), run_pre]
    apply (cancel_epi (λ_ I).inv).mp
    apply SSet.yonedaEquiv.injective
    let t : I.{u} _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    have ht : t = SSet.stdSimplex.edge 1 0 1 (by decide) := by
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    let x := (mappingUnitEquiv k _ _ u).app (op ⦋1⦌) PUnit.unit
    have hx : x = ((mappingModule k (mappingCone f) T).σ 0).hom ((vertexHomEquiv k _ _).symm u) :=
      (congrFun ((mappingUnitEquiv k _ _ u).naturality (SimplexCategory.σ (0 : Fin 1)).op)
        PUnit.unit).trans (congrArg ((mappingModule k (mappingCone f) T).σ 0).hom
          (mappingUnitEquiv_vertex k _ _ u))
    change ((mappingSSetEnrichment k).comp F (mappingCone f) T).app (op ⦋1⦌)
      ((underlying (mappingModule k F (mappingCone f))).map (𝟙 ⦋1⦌).op (conePath k f), x) =
        (run ((endpointComparison k T f ≫ pullback.snd _ _) ≫ incl (mappingModule k F T))).app
          (op ⦋1⦌) (x, t)
    rw [op_id, CategoryTheory.Functor.map_id, ht]
    refine (post_conePath k f u).trans ?_
    rw [hx]
    rfl

end GLCFoundations.ConeTrack
