import GLCFiberTriangle

/-! # Fixed-source comparison induced by the coherent triangle -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex CochainComplex.HomComplex AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.FiberCone
open SimplicialModule AlexanderWhitney PathExtension ConeTrack TruncatedHom EndpointPath

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (K : CochainComplex A ℤ) {F G : CochainComplex A ℤ}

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

private theorem read_comp {n : ℕ} (x : (mappingModule k K F) _⦋n⦌) :
    (simplexRead k K G n).hom (composeSimplex k K F G (constMap k a n) x) =
      ((simplexRead k K F n).hom x).comp (Cochain.ofHom a) (add_zero _) := by
  have e (i : ℕ) : back (zero_add i) = 𝟙 _ := by
    ext l
    simp [back, SimplexCategory.subinterval]
  rw [composeSimplex_read]
  simp only [const_natural]
  cases n with
  | zero =>
    rw [sumCuts_zero, e, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      LinearMap.id_apply, const_zero]
  | succ n =>
    rw [sumCuts_left, e, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      LinearMap.id_apply, const_zero]
    simp only [sumCuts, const_succ, Cochain.comp_zero, Finset.sum_const_zero, add_zero]

private theorem read_push (n : ℕ) :
    (push k K a).app (op ⦋n⦌) ≫ simplexRead k K G n =
    simplexRead k K F n ≫ (postcompose (R := k) (F := K) a).f (-(n : ℤ)) := by
  let D := linearHomComplex k K F
  let L := linearHomComplex k K G
  let p := postcompose (R := k) (F := K) a
  rw [push_eq]
  change (Abelian.DoldKan.Γ.map (ConnectiveFiber.tr.map p)).app _ ≫
    top (ConnectiveFiber.tr.obj L) n ≫ read L n =
    (top (ConnectiveFiber.tr.obj D) n ≫ read D n) ≫ p.f _
  rw [← Category.assoc, top_map, Category.assoc, ConnectiveFiber.read_map, Category.assoc]

/-- Postcomposition in the simplicial category agrees with the original
covariant mapping-module functor in every simplicial degree. -/
theorem postcomposition :
    (ρ_ (underlying (mappingModule k K F))).inv ≫
      (underlying (mappingModule k K F) ◁ mappingUnitEquiv k F G a) ≫
      (mappingSSetEnrichment k).comp K F G =
    underlyingMap (push k K a) := by
  let X := underlying (mappingModule k K F)
  let u : X ⟶ underlying (mappingModule k K G) :=
    (ρ_ X).inv ≫ (X ◁ mappingUnitEquiv k F G a) ≫ (mappingSSetEnrichment k).comp K F G
  let b := underlyingMap (push k K a)
  have e : PathPrism.linear u = PathPrism.linear b := by
    apply simplexRead_ext
    intro n
    suffices (PathPrism.linear u).app (op ⦋n⦌) ≫ simplexRead k K G n =
        (PathPrism.linear b).app (op ⦋n⦌) ≫ simplexRead k K G n from
      fun x => congrArg (fun m => ModuleCat.Hom.hom m x) this
    apply ModuleCat.free_hom_ext
    intro x
    change (simplexRead k K G n).hom
      (ModuleCat.freeDesc (M := (mappingModule k K G) _⦋n⦌) (u.app _) (ModuleCat.freeMk x)) =
      (simplexRead k K G n).hom
      (ModuleCat.freeDesc (M := (mappingModule k K G) _⦋n⦌) (b.app _) (ModuleCat.freeMk x))
    rw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    change (simplexRead k K G n).hom
        (((mappingSSetEnrichment k).comp K F G).app (op ⦋n⦌) (x, constMap k a n)) =
      ((push k K a).app (op ⦋n⦌) ≫ simplexRead k K G n).hom x
    rw [mappingSSetEnrichment_comp, read_comp, read_push]
    rfl
  change u = b
  rw [← PathPrism.generators_linear u, ← PathPrism.generators_linear b, e]

end Restriction

variable (f : F ⟶ G) [HasHomotopyCofiber f]

abbrev endpointFiber (a : F ⟶ G) :=
  EndpointPath.fiber (mappingModule k K G) (underlyingMap (push k K a))

private abbrev domain := underlying (mappingModule k K (obj f))

/-- Precompose the actual triangle path by the variable map into the shifted cone. -/
def whisker : domain k K f ⊗ I ⟶ underlying (mappingModule k K G) :=
  (domain k K f ◁ (SSet.yonedaEquiv (X := underlying (mappingModule k (obj f) G))).symm
    (fiberPath f k)) ≫ (mappingSSetEnrichment k).comp K (obj f) G

private theorem time_map (j : SimplexCategoryᵒᵖ) (i : Fin 2) :
    (SSet.stdSimplex.const.{u} 1 i j).down =
      SimplexCategory.const j.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1-i) := by
  change (_ : j.unop ⟶ ⦋1⦌) = _
  ext l : 3
  fin_cases i <;> rfl

theorem whisker_start : endpoint (domain k K f) 0 ≫ whisker k K f = zeroOn _ _ := by
  apply NatTrans.ext
  funext j x
  let X := mappingModule k (obj f) G
  have e : (underlying X).map (SSet.stdSimplex.const.{u} 1 0 j).down.op (fiberPath f k) =
      (0 : X.obj j) := by
    rw [time_map, op_comp, FunctorToTypes.map_comp_apply]
    change (X.map (SimplexCategory.const j.unop ⦋0⦌ 0).op).hom ((X.δ 1).hom (fiberPath f k)) = 0
    rw [fiberPath_src, map_zero]
  change ((mappingSSetEnrichment k).comp K (obj f) G).app j
    (x, (underlying X).map (SSet.stdSimplex.const.{u} 1 0 j).down.op (fiberPath f k)) = _
  rw [e]
  change composeSimplex k K (obj f) G (n := j.unop.len) 0 x = 0
  rw [composeSimplex, TensorProduct.zero_tmul, map_zero]

theorem whisker_end :
    endpoint (domain k K f) 1 ≫ whisker k K f =
      underlyingMap (push k K (π f)) ≫ underlyingMap (push k K f) := by
  have h : push k K (π f ≫ f) =
      push k K (π f) ≫ push k K f := by
    rw [push_eq, push_eq, push_eq, postcompose_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
  trans underlyingMap (push k K (π f ≫ f))
  · rw [← postcomposition]
    apply NatTrans.ext
    funext j x
    let X := mappingModule k (obj f) G
    have e : (underlying X).map (SSet.stdSimplex.const.{u} 1 1 j).down.op (fiberPath f k) =
        (mappingUnitEquiv k _ _ (π f ≫ f)).app j PUnit.unit := by
      rw [time_map, op_comp, FunctorToTypes.map_comp_apply]
      change (X.map (SimplexCategory.const j.unop ⦋0⦌ 0).op).hom ((X.δ 0).hom (fiberPath f k)) = _
      rw [fiberPath_tgt]
      rfl
    exact congrArg (fun y => ((mappingSSetEnrichment k).comp K (obj f) G).app j (x,y)) e
  · rw [h]
    rfl

/-- The map induced by the coherent triangle in all simplicial degrees. -/
def coneMap : domain k K f ⟶ endpointFiber k K f :=
  toFiber _ (underlyingMap (push k K (π f)))
    (pack _ (whisker k K f) (whisker_start k K f)) (by rw [pack_last, whisker_end])

theorem coneMap_fst :
    coneMap k K f ≫ pullback.fst _ _ = underlyingMap (push k K (π f)) :=
  toFiber_fst _ _ _ _

theorem coneMap_run : run ((coneMap k K f ≫ pullback.snd _ _) ≫ incl (mappingModule k K G)) =
    whisker k K f := by
  rw [coneMap, toFiber_snd, pack_incl, run_transpose]

end GLCFoundations.FiberCone
