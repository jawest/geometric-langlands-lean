import GLCUnionBridge
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
open scoped Classical
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {S K X Y : SSet.{u}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable (T : Tower K) (d : K ⟶ S)
namespace Steps
open Shell (source)
variable {T d} (F : Steps T d)

theorem anchor (i : ℕ) : Anchored (src (F.a i)) := by
  rw [F.start]
  exact anchored_of_initial (F.initial i)

theorem join_tips (v : ConeData d n) (i : ℕ)
    {x : T.U d i _⦋n+1⦌} {y : T.U d (i+1) _⦋n+1⦌}
    (l : (T.U d i).δ 0 x = (T.view d i).app _ v)
    (r : (T.U d (i+1)).δ 0 y = (T.view d (i+1)).app _ v) :
    (T.U d i).δ 0 x = (T.U d i).δ 0 ((T.step d i).app _ y) :=
  l.trans ((congrArg ((T.step d i).app _) r.symm).trans
    (FunctorToTypes.naturality _ _ (T.step d i) (SimplexCategory.δ 0).op y))

theorem union_point (v : ConeData d 0) : ∃ z, F.toUnion.app (op ⦋0⦌) z = v := by
  choose b start finish using fun i => (F.anchor i).edge ((T.view d i).app _ v)
  have meet (i : ℕ) : (T.U d i).δ 0 (F.a i) =
      src ((T.step d i).app _ (b (i+1))) :=
    (F.finish i).trans ((congrArg ((T.step d i).app _)
      ((start (i+1)).trans (F.start (i+1))).symm).trans
        (FunctorToTypes.naturality _ _ (T.step d i) (SimplexCategory.δ 1).op _))
  choose u hu lu ru using fun i => Frame.triangle _ _ _ (F.anchor i) (start i)
    (join_tips (T := T) v i (finish i) (finish (i+1))) (meet i)
  have diag (i : ℕ) : (drop (D (T.U d i))).app (op ⦋0⦌) (u i) = b i := by
    rw [Span.Under.seam_app,Span.seam_zero]
    exact lu i
  let z : Witness F 0 := ⟨u,fun i => by
    rw [first_edge,Span.base_zero]
    exact hu i,fun i => (ru i).trans (congrArg ((T.step d i).app _) (diag _).symm)⟩
  exact ⟨z,T.detection d fun i => (F.tail_eq z i).trans
    ((congrArg ((T.U d i).δ 0) (diag i)).trans (finish i))⟩

variable {F} (w : Shell F.bridge n)

theorem tile_based (i) : (w.map (F.tile i)).Based (F.a i) := fun j => (w.face j).front i

theorem leg_based (i) : (w.map (F.leg i)).Based (src (F.a i)) := fun j =>
  (source_diag ((w.face j).tile i)).trans
    (congrArg ((T.U d i).δ 1) ((first_edge _).symm.trans ((w.face j).front i)))

theorem tile_source (i) {u : T.U d i _⦋n+3⦌} (h : (w.map (F.tile i)).Matches u) :
    source (D (T.U d i)) (n+1) u = F.a i :=
  (source_tail (X := D (T.U d i)) u).trans
    ((congrArg (source _ n) (h 0)).trans (tile_based w i 0))

theorem step_match (i) {b : T.U d (i+1) _⦋n+2⦌} (h : (w.map (F.leg (i+1))).Matches b) :
    ((w.map (F.tile i)).map (Dmap (drop (T.U d i)))).Matches ((T.step d i).app _ b) :=
  fun j => ((w.map (F.leg (i+1))).project (Dmap (T.step d i)) h j).trans
    ((w.face j).seam i).symm

variable (F)

theorem union_covers : Covers F.toUnion := by
  refine ⟨F.union_point,?_⟩
  intro n w v e
  have h (i) : ((w.map (F.leg i)).map (drop (T.U d i))).Matches ((T.view d i).app _ v) :=
    fun j => ((w.map F.toUnion).project (T.view d i) e j).trans (F.tail_eq _ i)
  choose b hb eb using fun i => (F.anchor i).fill _ (leg_based w i) _ (h i)
  choose u hu ru lu using fun i => Frame.wing (F.anchor i) _ (tile_based w i) _ _
    (hb i) (step_match w i (hb (i+1))) (join_tips (T := T) v i (eb i) (eb (i+1)))
  let z : Witness F (n+1) := ⟨u,fun i => tile_source w i (hu i),
    fun i => (ru i).trans (congrArg ((T.step d i).app _) (lu _).symm)⟩
  exact ⟨z,fun j => Witness.ext (funext fun i => hu i j),
    T.detection d fun i => (F.tail_eq z i).trans ((congrArg ((T.U d i).δ 0) (lu i)).trans (eb i))⟩

end Steps
end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
