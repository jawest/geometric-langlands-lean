import GLCSpanDeformation
/-!
# The actual cone square induces the comparison on fixed-vertex cocones

Read the two triangles of the simplicial square. For every flag, compose
their arms and full interval maps with the variable simplex out of the
cone. These four formulas determine the resulting joined simplices.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open SimplicialModule MappingFiber PathExtension EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ} (f : F ⟶ G)
  {n m : ℕ} {i j : V.{u} n}


open scoped ZeroObject
variable [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]

/-- The two triangles really form a vertex of the restriction fiber. -/
def squarePoint : (fixedOpp k (mappingCone f) f 0) _⦋0⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨⟨coneTriangle k f,?_,?_⟩,⟨zeroTriangle k f,?_,?_⟩,?_⟩
  · erw [Span.base_zero]
    exact (coneTriangle_faces k f).1
  · apply simplicialNerveVertices.injective
    rfl
  · erw [Span.base_zero]
    exact (zeroTriangle_faces k f).1
  · apply simplicialNerveVertices.injective
    rfl
  erw [seam_zero]
  exact diagonal k f

theorem squarePoint_faces :
    (squarePoint k f).left.val = (cocone k f).app (op ⦋2⦌) lower ∧
    (squarePoint k f).right.val = (cocone k f).app (op ⦋2⦌) upper :=
  ⟨(cocone_triangles k f).1.symm,(cocone_triangles k f).2.symm⟩

private theorem shortRoute (t : SimplexCategoryᵒᵖ) :
    route (i := first.{u} 0) 1 (direct t) (clock t 0) =
      ((SimplicialThickening.functor (act (SimplexCategory.δ (0 : Fin 3)))).map
        (pt (first 1)) (pt (last 1))).app t (direct t) := by
  apply flags_ext
  intro r
  ext x
  rw [route_mem]
  change _ ↔ ∃ y : V.{u} 1, y ∈ Set.univ ∧ act (SimplexCategory.δ (0 : Fin 3)) y = x
  constructor
  · rintro (rfl|⟨_,rfl⟩|⟨⟨y⟩,_,rfl⟩)
    · exact ⟨first _,Set.mem_univ _,rfl⟩
    · exact ⟨first _,Set.mem_univ _,rfl⟩
    fin_cases y
    exact ⟨last _,Set.mem_univ _,rfl⟩
  rintro ⟨⟨y⟩,_,rfl⟩
  fin_cases y
  · exact .inl rfl
  exact .inr (.inr ⟨first 0,Set.mem_univ _,rfl⟩)

private theorem longRoute (t : SimplexCategoryᵒᵖ) (b : I.{u}.obj t) :
    route (i := first 0) 0 (direct t) b =
      (paths (src 0) (tag (first 0))).map b.down.op intervalFlag := by
  apply flags_ext
  intro r
  ext x
  rw [route_mem]
  obtain ⟨x⟩ := x
  change _ ↔ ULift.up x ∈ (intervalFlag.{u}.obj (b.down.toOrderHom r)).I
  rw [intervalFlag_mem]
  constructor
  · rintro (e|⟨h,e⟩|⟨⟨y⟩,_,e⟩)
    · exact .inl (congrArg ULift.down e.symm)
    · exact .inr (.inr ⟨congrArg ULift.down e.symm,h⟩)
    fin_cases y
    exact .inr (.inl (congrArg ULift.down e.symm))
  rintro (rfl|rfl|⟨rfl,h⟩)
  · exact .inl rfl
  · exact .inr (.inr ⟨first 0,Set.mem_univ _,rfl⟩)
  exact .inr (.inl ⟨h,rfl⟩)

variable (t : SimplexCategoryᵒᵖ)

theorem square_arm :
    letI := mappingSimplicialCategory (A := A) k
    (arm (squarePoint k f).left (first 0)).app t (direct t) =
      (mappingUnitEquiv k G _ (mappingCone.inr f)).app t PUnit.unit := by
  letI := mappingSimplicialCategory (A := A) k
  let w := (squarePoint k f).left
  change value w (d := 1) (at_mid w) (i := first 0) (direct t) (clock t 0) = _
  rw [value,shortRoute]
  exact same_val (x := first 1) (y := last 1) (coneTriangle_faces k f).2.1
    (at_mid w) (at_tag w (first 0)) rfl rfl (direct t)

theorem square_track (b : I.{u}.obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (Span.track (squarePoint k f).left (first 0)).app t (direct t,b) =
      (underlying (mappingModule k F (mappingCone f))).map b.down.op (conePath k f) := by
  letI := mappingSimplicialCategory (A := A) k
  let w := (squarePoint k f).left
  change value w (d := 0) (at_src w) (i := first 0) (direct t) b = _
  rw [value,longRoute]
  refine Eq.trans ?_ (congrArg ((sHom F (mappingCone f)).map b.down.op) (coneTriangle_path k f))
  exact congrFun (((coneTriangle k f).map (pt (src 0)) (pt (tag (first 0)))).naturality
    b.down.op) intervalFlag

/-- Precomposition on the actual simplicial right mapping space. -/
def squareMap : rightMaps k T (mappingCone f) ⟶ fixedOpp k T f 0 :=
  rightCocone k T f ≫ coconeSection k T f 0

theorem squareMap_comparison :
    squareMap k T f ≫ coconeComparison k T f 0 = rightCocone k T f := by
  rw [squareMap,Category.assoc,section_comparison,Category.comp_id]

abbrev outFlag (z : (rightMaps k T (mappingCone f)) _⦋n⦌) :=
  ((rightIso k T (mappingCone f)).hom.app (op ⦋n⦌) z).down

variable (z : (rightMaps k T (mappingCone f)) _⦋n⦌)

theorem squareMap_arm :
    letI := mappingSimplicialCategory (A := A) k
    arm ((squareMap k T f).app _ z).left i = (outFlag k T f z).maps i ≫
      underlyingMap (restrict k T (mappingCone.inr f)) := by
  letI := mappingSimplicialCategory (A := A) k
  let x := (flagsMap (coconeMap k T f)).app (op ⦋n⦌) (outFlag k T f z)
  refine (realize_arm (Z := 0) (i := i) k T f x (noExtra k T F n)).trans ?_
  change ((outFlag k T f z).maps i ≫ coconeMap k T f) ≫ pullback.fst _ _ = _
  rw [Category.assoc,coconeMap_fst]

theorem squareMap_track :
    letI := mappingSimplicialCategory (A := A) k
    Span.track ((squareMap k T f).app _ z).left i =
      ((outFlag k T f z).maps i ▷ I) ≫ whisker k T f := by
  letI := mappingSimplicialCategory (A := A) k
  let x := (flagsMap (coconeMap k T f)).app (op ⦋n⦌) (outFlag k T f z)
  refine (realize_left (Z := 0) (i := i) k T f x (noExtra k T F n)).trans ?_
  have h : movie k T f x i = ((outFlag k T f z).maps i ▷ I) ≫ whisker k T f := by
    change run ((((outFlag k T f z).maps i ≫ coconeMap k T f) ≫ pullback.snd _ _) ≫
      incl (mappingModule k F T)) = _
    rw [Category.assoc,Category.assoc,run_pre,← Category.assoc,coconeMap_run]
  rw [← h]
  apply NatTrans.ext
  funext s a
  exact add_zero (show (mappingModule k F T).obj s from (movie k T f x i).app s a)

/-- These are the two arms and both complete paths, on every mixed
flag. In particular the domain parameter need not come from enriched
Hom. The two wings are determined by these tests by Span.side_ext. -/
theorem squareMap_post (a : (leg i).obj t) (b : I.{u}.obj t) :
    letI := mappingSimplicialCategory (A := A) k
    let c := squarePoint k f
    let p := (squareMap k T f).app (op ⦋n⦌) z
    let y := ((outFlag k T f z).maps i).app t a
    (arm p.left i).app t a =
      (sHomComp G (mappingCone f) T).app t ((arm c.left (first 0)).app t (direct t),y) ∧
    (Span.track p.left i).app t (a,b) =
      (sHomComp F (mappingCone f) T).app t
        ((Span.track c.left (first 0)).app t (direct t,b),y) ∧
    (arm p.right i).app t a =
      (sHomComp (0 : CochainComplex A ℤ) (mappingCone f) T).app t
        ((arm c.right (first 0)).app t (direct t),y) ∧
    (Span.track p.right i).app t (a,b) =
      (sHomComp F (mappingCone f) T).app t
        ((Span.track c.right (first 0)).app t (direct t,b),y) := by
  letI := mappingSimplicialCategory (A := A) k
  intro c p y
  dsimp only [p,c]
  rw [squareMap_arm,square_arm,← precomposition,squareMap_track,square_track]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [arm_zero k T f _ (isZero_zero _)]
    exact (zero_comp_apply (F := 0) (Z := mappingCone f) k T t y).symm
  let x := (flagsMap (coconeMap k T f)).app (op ⦋n⦌) (outFlag k T f z)
  have hp : Span.track p.right i = zeroOn (mappingModule k F T) _ :=
    realize_right (Z := 0) (i := i) k T f x (noExtra k T F n)
  have hc : (Span.track c.right (first 0)).app t (direct t,b) =
      (0 : (mappingModule k F (mappingCone f)).obj t) := by
    have e := track_end c.right (i := first 0) (direct t)
    exact e.trans (zero_comp_apply (F := F) (Z := 0) k (mappingCone f) t _)
  rw [hp,hc]
  change 0 = composeSimplex k F (mappingCone f) T (n := t.unop.len) y 0
  rw [composeSimplex,TensorProduct.tmul_zero,map_zero]

/-- A strict retraction for the square-induced map. The reverse composite
is treated by varying both the pullback and the extra path. -/
def squareInverse : fixedOpp k T f 0 ⟶ rightMaps k T (mappingCone f) :=
  coconeComparison k T f 0 ≫ rightInverse k T f

theorem squareMap_inverse : squareMap k T f ≫ squareInverse k T f = 𝟙 _ := by
  rw [squareInverse,← Category.assoc,squareMap_comparison,right_retraction]

end GLCFoundations.ConeTrack
