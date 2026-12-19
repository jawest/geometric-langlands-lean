import GLCPairRectResult
import GLCPairRectJoin
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k
variable {j l : X ⟶ Y} (q : Cofork j l)

def triangles (b : Bool) : N _⦋2⦌ := triangle (if b then l else j) q.π

theorem cone_faces (b : Bool) :
    (N).δ 2 (triangles q b) = edge (if b then l else j) ∧
    (N).δ 0 (triangles q b) = edge q.π ∧
    (N).δ 1 (triangles q b) = edge (j ≫ q.π) := by
  unfold triangles
  rw [(triangle_faces _ _).1,(triangle_faces _ _).2.1,(triangle_faces _ _).2.2]
  refine ⟨rfl,rfl,?_⟩
  cases b
  · rfl
  exact congrArg edge q.condition.symm

theorem cone_matches : Matches (triangles q) :=
  fun b a => ⟨(cone_faces q b).2.1.trans (cone_faces q a).2.1.symm,
    (cone_faces q b).2.2.trans (cone_faces q a).2.2.symm⟩

def realizeCofork : ConeData (strictPair j l) 0 where
  cells := joinCells _ (cone_matches q)
  tip := vertex q.pt
  base := by
    apply detect
    intro b
    refine Eq.trans ?_ (strictPair_edge j l b).symm
    refine Eq.trans ?_ (cone_faces q b).1
    change (N).map (front 1 0).op ((joinCells _ (cone_matches q)).app (op ⦋1⦌) (generator b)) = _
    rw [join_on,show front 1 0 = SimplexCategory.δ (2 : Fin 3) from by ext i : 3; fin_cases i <;> rfl]
    rfl
  tail := by
    refine (joinCone _ (cone_matches q)).tail.trans ?_
    exact congrArg (Cocones.fixed K) (show (N).δ 0 ((N).δ 1 (triangles q false)) = vertex q.pt
      from simplicialNerveVertices.injective rfl)

/-- Agreement with a single ordinary cofork on every simplex,
including the pure tip and all degeneracies. -/
theorem rectify {d : K.{u+1} ⟶ LinearPost.nerve k} (c : ConeData d 0) :
    ∃ (X Y : Obj k) (f g : X ⟶ Y) (r : Cofork f g),
      newDiagram c = strictPair f g ∧
      (newCocone c).cells = (realizeCofork r).cells ∧ c.tip = vertex r.pt := by
  obtain ⟨A,B,C,f,g,p,h,v,a,b⟩ := strict_cofork c
  let r : Cofork f g := Cofork.ofπ p h
  have e : (newCocone c).cells = (realizeCofork r).cells := by
    apply detect
    intro i
    refine Eq.trans ?_ (join_on _ (cone_matches r) i).symm
    cases i
    · exact a
    exact b
  refine ⟨A,B,f,g,r,v,e,?_⟩
  have m := (newCocone c).tail
  rw [e,(realizeCofork r).tail] at m
  exact congrFun (NatTrans.congr_app m.symm _) (generator false)

end GLCFoundations.PairRect
