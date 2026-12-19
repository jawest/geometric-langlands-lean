import GLCBranchRectData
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
open EqualRect (insert_target insert_middle link common_panel)
open DoubleRect (turn)

theorem assemble (T : Input J (LinearPost.nerve k)) : Nonempty (Steps T) := by
  choose F F0 F1 F2 P using fun i => insert_target (T.cell i)
  let M (i : J) := (N).δ 3 (F i)
  have a0 (i : J) : (N).δ 0 (F i) = turn T.right :=
    (F0 i).trans (congrArg turn (T.shared0 i))
  have a1 (i : J) : (N).δ 1 (F i) = turn T.left :=
    (F1 i).trans (congrArg turn (T.shared1 i))
  have r (i : J) : (N).δ 0 (M i) = replacement T.right :=
    ((N).δ_comp_δ_apply (i:=0) (j:=2) (by decide) (F i)).trans
      ((congrArg ((N).δ 2) (a0 i)).trans (bridge_faces _).2.2.1)
  have l (i : J) : (N).δ 1 (M i) = replacement T.left :=
    ((N).δ_comp_δ_apply (i:=1) (j:=2) (by decide) (F i)).trans
      ((congrArg ((N).δ 2) (a1 i)).trans (bridge_faces _).2.2.1)
  let g := first T.right
  let h := start (short12 T.right)
  have w : (N).δ 0 (replacement T.left) = (N).δ 0 (replacement T.right) := by
    have eq : (N).δ 0 (turn T.left) = (N).δ 0 (turn T.right) :=
      (bridge_faces _).1.trans ((congrArg PairRect.corner T.seam).trans (bridge_faces _).1.symm)
    refine (congrArg ((N).δ 0) (bridge_faces T.left).2.2.1.symm).trans
      (Eq.trans ?_ (congrArg ((N).δ 0) (bridge_faces T.right).2.2.1))
    exact ((N).δ_comp_δ_apply (i:=0) (j:=1) (by decide) (turn T.left)).trans
      ((congrArg ((N).δ 1) eq).trans
        ((N).δ_comp_δ_apply (i:=0) (j:=1) (by decide) (turn T.right)).symm)
  obtain ⟨a,v⟩ := link g h (first T.left) (start (short12 T.left)) w
  obtain ⟨E,u0,u1,u3⟩ := common_panel g h
  choose j U eq p q z y using fun i =>
    insert_middle g h a E u0 u1 u3 (M i) (r i) ((l i).trans v)
  refine ⟨⟨_,_,_,_,g,h,a,j,eq,F,M,U,E,rfl,v,u0,u1,u3,a0,a1,F2,fun _ => rfl,?_,p,q,z,y⟩⟩
  intro i
  rw [← T.shared0 i]
  exact P i

namespace Steps
variable {T : Input J (LinearPost.nerve k)} (p : Steps T)

/-- Restriction keeps the choices, including the wall and the two
bundles. There is no new horn choice at a repeated label. -/
def pull {I : Type*} (f : I → J) : Steps (T.pull f) :=
  ⟨p.A,p.B,p.C,p.D,p.g,p.h,p.a,p.j ∘ f,fun i => p.equalizes (f i),
    p.target ∘ f,p.middle ∘ f,p.source ∘ f,p.wall,p.right,p.left,p.w0,p.w1,p.w3,
    fun i => p.t0 (f i),fun i => p.t1 (f i),fun i => p.t2 (f i),fun i => p.t3 (f i),
    fun i => p.tracks (f i),fun i => p.s0 (f i),fun i => p.s1 (f i),fun i => p.s2 (f i),
    fun i => p.s4 (f i)⟩

def pair (f : Bool → J) : EqualRect.Steps (T.cell ∘ f) :=
  ⟨p.A,p.B,p.C,p.D,p.g,p.h,p.a,p.j ∘ f,fun i => p.equalizes (f i),
    p.target ∘ f,p.middle ∘ f,p.source ∘ f,p.wall,
    fun i => (p.t0 _).trans (congrArg turn (T.shared0 _).symm),
    fun i => (p.t1 _).trans (congrArg turn (T.shared1 _).symm),
    fun i => p.t2 (f i),fun i => p.t3 (f i),
    fun i => by dsimp only [Function.comp_apply]; rw [T.shared0]; exact p.tracks (f i),
    fun i => p.s0 (f i),fun i => p.s1 (f i),fun i => p.s2 (f i),fun i => p.s4 (f i)⟩

theorem remembers {i j : J} (e : p.j i = p.j j) :
    HEq (trianglePath ((N).δ 3 (T.cell i))) (trianglePath ((N).δ 3 (T.cell j))) := by
  let f : Bool → J := fun b => if b then j else i
  exact (p.pair f).remembers (fun a b =>
    ⟨(T.shared0 _).trans (T.shared0 _).symm,(T.shared1 _).trans (T.shared1 _).symm⟩)
    (b:=false) (a:=true) e

end Steps

end GLCFoundations.BranchRect
