import GLCAssembleLeading

/-! # Simultaneous comparison of a glued diagram and its span of apexes

The extra coordinates are the comparisons out of the two chosen local
cocones and their two coherent triangles in the overlap. In particular
the triangles share a diagonal even in positive parameter degrees.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open Shell (source)
open Span.Under (Joined)
structure Frame (P X Y B S : SSet.{u}) where
  l : P ⟶ X
  r : P ⟶ Y
  a : X ⟶ B
  b : Y ⟶ B
  sq : IsPullback l r a b
  t : B ⟶ S
  x : X _⦋0⦌
  y : Y _⦋0⦌
  α : B _⦋1⦌
  β : B _⦋1⦌
  left : B.δ 0 α = a.app _ x
  right : B.δ 0 β = b.app _ y
  same : src α = src β

namespace Frame
variable (F : Frame P X Y B S)
abbrev f := F.t.app _ F.α
abbrev g := F.t.app _ F.β
abbrev apexes := Span.Under.under F.f F.g

@[ext] structure Witness (F : Frame P X Y B S) (n : ℕ) where
  old : (D X) _⦋n⦌
  new : (D Y) _⦋n⦌
  tracks : Joined F.α F.β n
  sx : source X n old = F.x
  sy : source Y n new = F.y
  low : B.δ 0 tracks.left = F.a.app _ old
  high : B.δ 0 tracks.right = F.b.app _ new

variable {F}

theorem source_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n+1⦌) :
    source X m ((D X).map θ.op x) = source X n x := by
  change X.map _ (X.map (Span.shift θ).op _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp]
  rfl

theorem edge_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (p : X ⟶ B)
    {x : X _⦋n+1⦌} {z : B _⦋n+2⦌} (h : B.δ 0 z = p.app _ x) :
    B.δ 0 (B.map (Span.shift (Span.shift θ)).op z) =
      p.app _ (X.map (Span.shift θ).op x) := by
  change B.map _ (B.map _ _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,Span.Under.drop_shift,op_comp,
    FunctorToTypes.map_comp_apply,FunctorToTypes.naturality]
  exact congrArg (B.map _) h

def Witness.pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (z : Witness F n) : Witness F m where
  old := (D X).map θ.op z.old
  new := (D Y).map θ.op z.new
  tracks := z.tracks.pull θ
  sx := (source_pull _ _).trans z.sx
  sy := (source_pull _ _).trans z.sy
  low := edge_pull _ _ z.low
  high := edge_pull _ _ z.high

variable (F)

def bridge : SSet.{u} where
  obj t := Witness F t.unop.len
  map θ := Witness.pull (Right.arr θ.unop)
  map_id t := by
    funext z
    change z.pull (𝟙 _) = z
    apply Witness.ext
    · exact FunctorToTypes.map_id_apply (D X) _
    · exact FunctorToTypes.map_id_apply (D Y) _
    exact FunctorToTypes.map_id_apply (Span.Under.under F.α F.β) _
  map_comp {r s t} θ ψ := by
    funext z
    apply Witness.ext
    · exact FunctorToTypes.map_comp_apply (D X) θ ψ _
    · exact FunctorToTypes.map_comp_apply (D Y) θ ψ _
    exact FunctorToTypes.map_comp_apply (Span.Under.under F.α F.β) θ ψ _

def old : F.bridge ⟶ D X where
  app _ z := z.old
  naturality _ _ _ := rfl
def new : F.bridge ⟶ D Y where
  app _ z := z.new
  naturality _ _ _ := rfl
def low : F.bridge ⟶ D (D B) where
  app _ z := z.tracks.left
  naturality _ _ _ := rfl
def high : F.bridge ⟶ D (D B) where
  app _ z := z.tracks.right
  naturality _ _ _ := rfl

theorem same_tail {z : B _⦋n+2⦌} :
    B.δ 0 (B.δ 0 z) = B.map (Span.tailBlock n).op z := by
  rw [← Span.Under.tail_app,Span.Under.seam_app,Span.Under.seam_face]
  exact (SSet.δ_comp_δ_apply (Fin.zero_le (0 : Fin (n+2))) z).symm

theorem common : (F.old ≫ drop X) ≫ F.a = (F.new ≫ drop Y) ≫ F.b := by
  apply NatTrans.ext
  funext t z
  change F.a.app _ (X.map (SimplexCategory.δ 0).op z.old) =
    F.b.app _ (Y.map (SimplexCategory.δ 0).op z.new)
  rw [FunctorToTypes.naturality,FunctorToTypes.naturality,← z.low,← z.high]
  exact same_tail.trans ((Span.Under.same_tail z.tracks).trans same_tail.symm)

def toGlued : F.bridge ⟶ P := F.sq.lift _ _ F.common

theorem old_eq (z : Witness F n) : F.l.app _ (F.toGlued.app (op ⦋n⦌) z) = X.δ 0 z.old :=
  congrFun (NatTrans.congr_app (F.sq.lift_fst _ _ F.common) _) z
theorem new_eq (z : Witness F n) : F.r.app _ (F.toGlued.app (op ⦋n⦌) z) = Y.δ 0 z.new :=
  congrFun (NatTrans.congr_app (F.sq.lift_snd _ _ F.common) _) z

def toSpan : F.bridge ⟶ F.apexes where
  app t z := {
    left := F.t.app _ z.tracks.left
    right := F.t.app _ z.tracks.right
    front := (FunctorToTypes.naturality _ _ F.t _ _).symm.trans (congrArg (F.t.app _) z.tracks.front)
    other := (FunctorToTypes.naturality _ _ F.t _ _).symm.trans (congrArg (F.t.app _) z.tracks.other)
    shared := by
      rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality,z.tracks.shared] }
  naturality i j θ := by
    funext z
    apply Joined.ext <;> exact FunctorToTypes.naturality _ _ F.t
      (Span.shift (Span.shift (Right.arr θ.unop))).op _

theorem apex_eq : F.toGlued ≫ F.l ≫ F.a ≫ F.t = F.toSpan ≫ Span.Under.target F.f F.g := by
  apply NatTrans.ext
  funext t z
  change F.t.app _ (F.a.app _ (F.l.app _ (F.toGlued.app _ z))) =
    S.map (Span.tailBlock t.unop.len).op (F.t.app _ z.tracks.left)
  rw [← FunctorToTypes.naturality,← same_tail]
  have h := F.old_eq (n := t.unop.len) z
  refine congrArg (F.t.app _) ((congrArg (F.a.app _) h).trans ?_)
  exact (FunctorToTypes.naturality _ _ F.a (SimplexCategory.δ 0).op z.old).trans
    (congrArg (B.δ 0) z.low.symm)
end Frame
end GLCFoundations.CoherentNerve.Cocones.Assembly
