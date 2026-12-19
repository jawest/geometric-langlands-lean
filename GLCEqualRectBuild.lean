import GLCEqualRectSecond
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k
open DoubleRect (turn)

def Compatible (T : Bool → S _⦋3⦌) : Prop :=
  ∀ b a, S.δ 0 (T b) = S.δ 0 (T a) ∧ S.δ 1 (T b) = S.δ 1 (T a)

/-- Vertices in the input are A,B,C,D. The two insertions duplicate
C and then B. The new maps land in the bundles over the next vertex. -/
structure Steps (T : Bool → N _⦋3⦌) where
  A : Obj k
  B : Obj k
  C : Obj k
  D : Obj k
  g : B ⟶ C
  h : C ⟶ D
  a : A ⟶ C
  j : Bool → (A ⟶ bundle g)
  equalizes : ∀ b, j b ≫ start g = a
  target : Bool → N _⦋4⦌
  middle : Bool → N _⦋3⦌
  source : Bool → N _⦋4⦌
  wall : N _⦋3⦌
  t0 : ∀ b, (N).δ 0 (target b) = turn ((N).δ 0 (T b))
  t1 : ∀ b, (N).δ 1 (target b) = turn ((N).δ 1 (T b))
  t2 : ∀ b, (N).δ 2 (target b) = T b
  t3 : ∀ b, (N).δ 3 (target b) = middle b
  tracks : ∀ b, Tracks (projected ((N).δ 0 (T b))) ((N).δ 3 (middle b)) ((N).δ 3 (T b))
  s0 : ∀ b, (N).δ 0 (source b) = wall
  s1 : ∀ b, (N).δ 1 (source b) = middle b
  s2 : ∀ b, (N).δ 2 (source b) = triple (j b) (start g) h
  s4 : ∀ b, (N).δ 4 (source b) = turn ((N).δ 3 (middle b))

theorem assemble (T : Bool → N _⦋3⦌) (e : Compatible T) : Nonempty (Steps T) := by
  choose F F0 F1 F2 P using fun b => insert_target (T b)
  let M (b : Bool) := (N).δ 3 (F b)
  let R := (N).δ 0 (T false)
  let L := (N).δ 1 (T false)
  have r (b : Bool) : (N).δ 0 (M b) = replacement R := by
    refine ((N).δ_comp_δ_apply (i:=0) (j:=2) (by decide) (F b)).trans ?_
    erw [F0,(e b false).1]
    exact (bridge_faces R).2.2.1
  have l (b : Bool) : (N).δ 1 (M b) = replacement L := by
    refine ((N).δ_comp_δ_apply (i:=1) (j:=2) (by decide) (F b)).trans ?_
    erw [F1,(e b false).2]
    exact (bridge_faces L).2.2.1
  let g := first R
  let h := start (short12 R)
  have w : (N).δ 0 (replacement L) = (N).δ 0 (replacement R) := by
    rw [← l false,← r false]
    exact same _
  obtain ⟨a,v⟩ := link g h (first L) (start (short12 L)) w
  obtain ⟨E,u0,u1,u3⟩ := common_panel g h
  choose j U eq p q z y using fun b =>
    insert_middle g h a E u0 u1 u3 (M b) (r b) ((l b).trans v)
  exact ⟨⟨_,_,_,_,g,h,a,j,eq,F,M,U,E,F0,F1,F2,fun _ => rfl,P,p,q,z,y⟩⟩

namespace Steps
variable {T : Bool → (LinearPost.nerve k) _⦋3⦌} (p : Steps T)
def cofork : Cofork (p.j false) (p.j true) :=
  Cofork.ofπ (start p.g) ((p.equalizes false).trans (p.equalizes true).symm)

/-- The independent apex map is p.h, after the strict cofork. -/
abbrev bottom (b : Bool) := triple (p.j b) p.cofork.π p.h

theorem bottom_faces (b : Bool) :
    (N).δ 0 (p.bottom b) = triangle (start p.g) p.h ∧
    (N).δ 1 (p.bottom b) = triangle p.a p.h ∧
    (N).δ 3 (p.bottom b) = triangle (p.j b) p.cofork.π := by
  obtain ⟨u,v,w⟩ := triple_faces (p.j b) (start p.g) p.h
  rw [p.equalizes] at v
  exact ⟨u,v,w⟩

end Steps

end GLCFoundations.EqualRect
