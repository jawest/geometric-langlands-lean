import GLCUnionChoice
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
open FieldStages.Weights.Telescope (spine generator meeting assemble_gen spine_ext
  both_left both_right back_one)

variable {F} [SSet.Quasicategory S]
variable (w : Shell F.bridge n) (q : ConeData F.seq (n+1))
  (e : (w.map F.toSpine).Matches q)

omit [SSet.Quasicategory S] in
include e in
theorem panel_match (i) :
    ((w.map (F.tile i)).map (Dmap (Dmap (target (T.part d i))))).Matches (raw q i) :=
  fun j => ((w.map F.toSpine).project (F.panel i) e j).trans (raw_assemble _ i)

include e in
theorem lift_diagonal (i) (b : T.U d i _⦋n+2⦌)
    (hb : (w.map (F.leg i)).Matches b) (eq : b.tip = diag q i) :
    ∃ u, (w.map (F.tile i)).Matches u ∧
      (drop (D (T.U d i))).app (op ⦋n+1⦌) u = b ∧ u.tip = raw q i := by
  let v := (w.map (F.tile i)).cone b (tile_based w i) hb
  have hv : v.Based (src (F.a i)) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      change source (T.U d i) (n+1) b = _
      rw [source_tail,hb 0]
      exact leg_based w i 0
    | succ j =>
      change source (T.U d i) (n+1) ((w.face j).tile i) = _
      exact (source_tail _).trans (leg_based w i j)
  have ev : (v.map (Dmap (target (T.part d i)))).Matches (raw q i) := by
    intro j
    induction j using Fin.cases with
    | zero => exact eq.symm
    | succ j =>
      have t := panel_match w q e i j
      rw [D_face] at t
      exact t
  obtain ⟨u,hu,pu⟩ := v.lift_front (target_lifts _) hv _ ev
  obtain ⟨h,l⟩ := (Shell.cone_matches _ _ _ _ _).mp hu
  exact ⟨u,h,l,pu⟩

variable (F)
/-- Lift successively from stage zero. At each step first fill the tile
with the previous diagonal fixed, then lift its zeroth face through the
monic restriction to get the next diagonal. -/
theorem spine_covers : Covers F.toSpine := by
  refine ⟨F.spine_point,?_⟩
  intro n w q e
  let good (i : ℕ) (b : T.U d i _⦋n+2⦌) := (w.map (F.leg i)).Matches b ∧ b.tip = diag q i
  have ini : ∃ b, good 0 b := by
    have h := ((w.map (F.tile 0)).map (Dmap (Dmap (target (T.part d 0))))).project
      (drop (D S)) (panel_match w q e 0)
    exact Shell.lift_front _ (target_lifts _) (leg_based w 0) _ h
  let ok (i : ℕ) (z : T.U d i _⦋n+3⦌) := (w.map (F.tile i)).Matches z
  suffices ∃ z : Witness F (n+1), (∀ i, ok i (z.tile i)) ∧ assemble z = q by
    obtain ⟨z,h,r⟩ := this
    exact ⟨z,fun j => Witness.ext (funext fun i => h i j),r⟩
  apply propagate q good ok ini
  intro i b hb
  obtain ⟨u,hu,lu,pu⟩ := lift_diagonal w q e i b hb.1 hb.2
  have m : ((w.map (F.leg (i+1))).map (Dmap (T.step d i))).Matches ((T.U d i).δ 0 u) :=
    fun j => ((w.map (F.tile i)).project (Dmap (drop (T.U d i))) hu j).trans ((w.face j).seam i)
  obtain ⟨c,hc,pc⟩ := Shell.lift_front _ (step_lifts T d i) (leg_based w (i+1)) _ m
  exact ⟨c,⟨hc,(congrArg ConeData.tip pc).trans ((congrArg (S.δ 0) pu).trans (overlap q i))⟩,
    u,hu,tile_source w i hu,lu,pc.symm,pu⟩

end Steps
end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
