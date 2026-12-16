import GLCSpanPathFiber

/-!
# Comparing right morphisms of cocones with the path fiber of the cone square

On an n-simplex of the full undercategory right mapping space, the
parameter for the path fiber is the barycentric subdivision of Δ[n].
The time bit selects the empty subset or the full flagged subset.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
  (d : (fixedOpp k T f 0) _⦋0⦌) {n m : ℕ}


def coneMorphisms : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Under.maps (squarePoint k f) d

def coneProjection : coneMorphisms k T f d ⟶ rightMaps k T (mappingCone f) :=
  letI := mappingSimplicialCategory (A := A) k
  Under.project (squarePoint k f) d

def readProjection : rightMaps k T (mappingCone f) ⟶ Ex.{u,max u v} (rightMaps k T (mappingCone f)) :=
  letI := mappingSimplicialCategory (A := A) k
  Under.evaluate (mappingCone f) T

abbrev squareFiber := pathFiber (squareMap k T f) d

variable (x : (coneMorphisms k T f d) _⦋n⦌)

def coneMovie : Grid.{u,max u v} n ⊗ I ⟶ fixedOpp k T f 0 := by
  letI := mappingSimplicialCategory (A := A) k
  exact {
    app := fun t a => Under.square (m := t.unop.len) x (gate a.1.down.val a.2.down)
    naturality := by
      intro r s θ
      funext a
      exact square_pull x (m := r.unop.len) (gate a.1.down.val a.2.down) (arr θ.unop) }

theorem coneMovie_start : endpoint _ 0 ≫ coneMovie k T f d x = fixed d _ := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  change Under.square (m := t.unop.len) x (gate a.down.val (SimplexCategory.const _ _ 0)) = _
  rw [gate_start]
  exact square_empty (m := t.unop.len) x

theorem coneMovie_end : endpoint _ 1 ≫ coneMovie k T f d x =
    ((readProjection k T f).app (op ⦋n⦌) ((coneProjection k T f d).app _ x)) ≫ squareMap k T f := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  let z := ((readProjection k T f).app (op ⦋n⦌) ((coneProjection k T f d).app _ x)).app t a
  change Under.square (m := t.unop.len) x (gate a.down.val (SimplexCategory.const _ _ 1)) =
    (squareMap k T f).app t z
  rw [gate_end]
  have eq : outFlag (n := t.unop.len) k T f z =
      (embed (sHom (mappingCone f) T)).app t
        ((sample (Right.read (Under.arrow x))).app t a).down :=
    evaluate_read (Under.arrow x) a
  have aux {i : V.{u} t.unop.len} {s : SimplexCategoryᵒᵖ} (p : (leg i).obj s) (b : I.{u}.obj s) :=
    squareMap_post (n := t.unop.len) k T f s z p b
  have same {i : V.{u} t.unop.len} {s : SimplexCategoryᵒᵖ} (p : (leg i).obj s) (b : I.{u}.obj s) :=
    Under.square_post x (through a) p b
  simp only [eq] at aux
  apply Span.Pair.ext <;> apply side_ext <;> intro i <;> apply NatTrans.ext
  · funext s p
    exact (same p (clock s 0)).1.trans (aux p (clock s 0)).1.symm
  · funext s p
    exact (same p.1 p.2).2.1.trans (aux p.1 p.2).2.1.symm
  · funext s p
    exact (same p (clock s 0)).2.2.1.trans (aux p (clock s 0)).2.2.1.symm
  funext s p
  exact (same p.1 p.2).2.2.2.trans (aux p.1 p.2).2.2.2.symm

theorem coneMovie_natural (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    coneMovie k T f d ((coneMorphisms k T f d).map θ.op x) =
      (gridMap θ ▷ I) ≫ coneMovie k T f d x := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  refine (square_image x (l := t.unop.len) θ (gate a.1.down.val a.2.down)).trans ?_
  rw [gate_image]
  rfl

def coneTest : Grid.{u,max u v} n ⟶ squareFiber k T f d :=
  pairPath _ d _ (coneMovie k T f d x) (coneMovie_start k T f d x) (coneMovie_end k T f d x)

theorem coneTest_base : coneTest k T f d x ≫ baseMap _ _ =
    ((readProjection k T f).app (op ⦋n⦌) ((coneProjection k T f d).app _ x)) :=
  pairPath_base _ _ _ _ _ _

theorem coneTest_run : run (coneTest k T f d x ≫ pathMap _ _) = coneMovie k T f d x :=
  pairPath_run _ _ _ _ _ _

theorem coneTest_natural (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    coneTest k T f d ((coneMorphisms k T f d).map θ.op x) =
      gridMap θ ≫ coneTest k T f d x := by
  apply path_ext
  · rw [coneTest_base,Category.assoc,coneTest_base]
    exact congrFun ((coneProjection k T f d ≫ readProjection k T f).naturality θ.op) x
  rw [coneTest_run,Category.assoc,run_pre,coneTest_run,coneMovie_natural]

/-- A genuine simplicial map. The Ex on the target records precisely
which subdivision of the path-fiber tests is used. -/
def coneComparison : coneMorphisms k T f d ⟶ Ex.{u,max u v} (squareFiber k T f d) where
  app t x := coneTest (n := t.unop.len) k T f d x
  naturality r s θ := by
    funext a
    exact coneTest_natural (n := r.unop.len) (m := s.unop.len) k T f d a (arr θ.unop)

theorem coneComparison_base :
    coneComparison k T f d ≫ exMap (baseMap _ _) = coneProjection k T f d ≫ readProjection k T f := by
  apply NatTrans.ext
  funext t a
  exact coneTest_base (n := t.unop.len) k T f d a

end GLCFoundations.ConeTrack
