import GLCUnionSpine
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

variable {F}

/-- Left-to-right dependent choice, retaining the actual comparison tiles. -/
theorem propagate (q : ConeData F.seq n)
    (legOK : ∀ i, T.U d i _⦋n+1⦌ → Prop)
    (tileOK : ∀ i, T.U d i _⦋n+2⦌ → Prop)
    (init : ∃ b, legOK 0 b)
    (advance : ∀ i b, legOK i b → ∃ c, legOK (i+1) c ∧
      ∃ z : T.U d i _⦋n+2⦌, tileOK i z ∧ source (D (T.U d i)) n z = F.a i ∧
        (drop (D (T.U d i))).app (op ⦋n⦌) z = b ∧
        (T.U d i).δ 0 z = (T.step d i).app _ c ∧ z.tip = raw q i) :
    ∃ z : Witness F n, (∀ i, tileOK i (z.tile i)) ∧ assemble z = q := by
  let A (i) := {b // legOK i b}
  let next (i) (x : A i) : A (i+1) :=
    ⟨(advance i x.val x.property).choose,(advance i x.val x.property).choose_spec.1⟩
  let b : ∀ i, A i := Nat.rec (motive := A) ⟨init.choose,init.choose_spec⟩ next
  have h (i) : ∃ z : T.U d i _⦋n+2⦌, tileOK i z ∧ source (D (T.U d i)) n z = F.a i ∧
        (drop (D (T.U d i))).app (op ⦋n⦌) z = (b i).val ∧
        (T.U d i).δ 0 z = (T.step d i).app _ (b (i+1)).val ∧ z.tip = raw q i :=
    by
      have e : b (i+1) = next i (b i) := rfl
      rw [e]
      exact (advance i _ (b i).property).choose_spec.2
  choose u hu su lu ru pu using h
  let z : Witness F n := ⟨u,su,fun i => (ru i).trans
    (congrArg ((T.step d i).app _) (lu _).symm)⟩
  exact ⟨z,hu,detect fun i => (raw_assemble z i).trans (pu i)⟩

variable [SSet.Quasicategory S]
theorem step_lifts (T : Tower K) (d : K ⟶ S) (i : ℕ) : BeforeLast (T.step d i) := by
  letI : Mono (T.inc i) := (NatTrans.mono_iff_mono_app _).mpr fun _ =>
    (mono_iff_injective _).mpr fun _ _ e => Subtype.ext (congrArg ((T.dom (i+1)).ι.app _) e)
  intro n i' hi
  exact restrict_lifts (d := T.part d (i+1)) (e := T.part d i) (T.inc i) rfl hi

variable (F)
theorem spine_point (q : ConeData F.seq 0) : ∃ z, F.toSpine.app (op ⦋0⦌) z = q := by
  let good (i : ℕ) (b : T.U d i _⦋1⦌) := src b = F.x i ∧ b.tip = diag q i
  have init : ∃ b, good 0 b := by
    apply lift_edge (target_lifts _) (F.x 0) (diag q 0)
    change src (X := S) (diag q 0) = _
    rw [← source_zero,diag,source_diag,front_eq]
    exact congrArg ConeData.tip (F.start 0)
  suffices ∃ z : Witness F 0, (∀ i, (fun (_ : T.U d i _⦋2⦌) => True)
      (z.tile i)) ∧ assemble z = q by
    obtain ⟨z,_,e⟩ := this
    exact ⟨z,e⟩
  apply propagate q good (fun _ _ => True) init
  intro i b hb
  have l := front_eq q i
  erw [Span.base_zero] at l
  have r : S.δ 1 (raw q i) = b.tip := by
    have h := hb.2.symm
    unfold diag at h
    rw [Span.Under.seam_app,Span.seam_zero] at h
    exact h
  obtain ⟨u,hu,tu,pu⟩ := Frame.zero_horn (target_lifts _) (F.a i) b
    ((F.start i).trans hb.1.symm) (raw q i) l r
  have hi : src ((T.U d i).δ 0 u) = (T.step d i).app _ (F.x (i+1)) :=
    (SSet.δ_comp_δ_apply (Fin.zero_le (1 : Fin 2)) u).symm.trans
      ((congrArg ((T.U d i).δ 0) hu).trans (F.finish i))
  obtain ⟨c,hc,pc⟩ := lift_edge (step_lifts T d i) _ _ hi
  refine ⟨c,⟨hc,(congrArg ConeData.tip pc).trans
    ((congrArg (S.δ 0) pu).trans (overlap q i))⟩,u,trivial,?_,?_,pc.symm,pu⟩
  · rw [first_edge,Span.base_zero]
    exact hu
  rw [Span.Under.seam_app,Span.seam_zero]
  exact tu

end Steps
end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
