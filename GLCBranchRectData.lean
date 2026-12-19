import GLCEqualRectTest
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.BranchRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {J : Type v}

local notation "N" => LinearPost.nerve k
open DoubleRect (turn)
open EqualRect (Tracks projected triple)

/-- The common triangles on 123 and 023 are retained even when J is empty. -/
structure Input (J : Type v) (S : SSet.{u}) where
  right : S _⦋2⦌
  left : S _⦋2⦌
  cell : J → S _⦋3⦌
  seam : S.δ 0 left = S.δ 0 right
  shared0 : ∀ i, S.δ 0 (cell i) = right
  shared1 : ∀ i, S.δ 1 (cell i) = left

def Input.pull {I : Type*} (T : Input J S) (f : I → J) : Input I S :=
  ⟨T.right,T.left,fun i => T.cell (f i),T.seam,fun i => T.shared0 (f i),fun i => T.shared1 (f i)⟩

/-- A single choice of the two bundles and the common comparison
wall for all branches. -/
structure Steps (T : Input J (LinearPost.nerve k)) where
  A : Obj k
  B : Obj k
  C : Obj k
  D : Obj k
  g : B ⟶ C
  h : C ⟶ D
  a : A ⟶ C
  j : J → (A ⟶ bundle g)
  equalizes : ∀ b, j b ≫ start g = a
  target : J → N _⦋4⦌
  middle : J → N _⦋3⦌
  source : J → N _⦋4⦌
  wall : N _⦋3⦌
  right : replacement T.right = triangle g h
  left : replacement T.left = triangle a h
  w0 : (N).δ 0 wall = triangle g h
  w1 : (N).δ 1 wall = triangle (start g) h
  w3 : (N).δ 3 wall = PairRect.corner (edge g)
  t0 : ∀ b, (N).δ 0 (target b) = turn T.right
  t1 : ∀ b, (N).δ 1 (target b) = turn T.left
  t2 : ∀ b, (N).δ 2 (target b) = T.cell b
  t3 : ∀ b, (N).δ 3 (target b) = middle b
  tracks : ∀ b, Tracks (projected T.right) ((N).δ 3 (middle b)) ((N).δ 3 (T.cell b))
  s0 : ∀ b, (N).δ 0 (source b) = wall
  s1 : ∀ b, (N).δ 1 (source b) = middle b
  s2 : ∀ b, (N).δ 2 (source b) = triple (j b) (start g) h
  s4 : ∀ b, (N).δ 4 (source b) = turn ((N).δ 3 (middle b))

namespace Steps
variable {T : Input J (LinearPost.nerve k)} (p : Steps T)

def fork : Cotrident p.j where
  pt := p.C
  ι :=
    { app := fun x => WalkingParallelFamily.casesOn x p.a (start p.g)
      naturality := by
        intro i l f
        cases f
        · exact (id_comp _).trans (comp_id _).symm
        · rename_i b
          exact (p.equalizes b).trans (comp_id _).symm }

abbrev bottom (i : J) := triple (p.j i) p.fork.π p.h

end Steps

end GLCFoundations.BranchRect
