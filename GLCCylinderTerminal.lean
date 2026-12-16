import GLCCylinderRetract

/-! # Transport of the incoming mapping-space criterion along a retract -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
open Reflection

abbrev revMap (φ : t ⟶ s) : t ⟶ s := (turn (arr φ.unop)).op

def revTime (b : I.obj t) : I.obj t := ULift.up (turn (arr b.down))

theorem revTime_map (φ : t ⟶ s) (b : I.obj t) :
    revTime (I.map φ b) = I.map (revMap φ) (revTime b) :=
  congrArg ULift.up (turn_comp (arr φ.unop) (arr b.down))

theorem revTime_clock (t) (j : Fin 2) :
    revTime (clock.{u} t j) = clock t j.rev := rfl

theorem turn_extend {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    turn (Right.extend θ) = Span.shift (turn θ) := by
  ext i : 3
  induction i using Fin.cases with
  | zero => simp [turn,Span.shift]; exact (congrArg Fin.rev (extend_tip θ)).trans (Fin.rev_last _)
  | succ i => simp [turn,Span.shift,Fin.rev_succ,Fin.rev_castSucc]; exact (congrArg Fin.rev (extend_old θ i.rev)).trans (Fin.rev_castSucc _)

variable (y q : X _⦋0⦌)
abbrev Mapped := (Cylinder.fiber (out y) q : SSet)
abbrev Inc := incoming (S := X) y q

def read (x : (Inc y q).obj t) : (Mapped y q).obj t :=
  let h := incoming_faces (n := t.unop.len) (S := X) (x := y) (y := q) x
  ⟨⟨x.val,h.1⟩,h.2⟩

def write (x : (Mapped y q).obj t) : (Inc y q).obj t := by
  let n := t.unop.len
  have et : turn (tip n) = SimplexCategory.const _ _ 0 := by
    ext i : 3; exact Fin.rev_last _
  have ei : turn (initial n) = SimplexCategory.δ 0 := by
    ext i : 3; simp [turn,initial,SimplexCategory.δ,Fin.rev_castSucc]
  refine ⟨x.val.val,?_,?_⟩
  · change X.map (turn (initial n)).op _ = _
    rw [ei]
    exact x.property
  change X.map (turn (tip n)).op _ = _
  rw [et]
  exact x.val.property

theorem read_map (φ : t ⟶ s) (x : (Inc y q).obj t) :
    read y q ((Inc y q).map φ x) = (Mapped y q).map (revMap φ) (read y q x) := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun θ => X.map θ.op x.val) (turn_extend (arr φ.unop))

theorem write_map (φ : t ⟶ s) (x : (Mapped y q).obj t) :
    write y q ((Mapped y q).map φ x) = (Inc y q).map (revMap φ) (write y q x) := by
  apply Subtype.ext
  have h := turn_extend (turn (arr φ.unop))
  rw [turn_turn] at h
  exact congrArg (fun θ => X.map θ.op x.val.val) h.symm

theorem forward (h : contracts (Inc y q)) : Shrinks (Mapped y q) := by
  obtain ⟨c,H,h₀,h₁⟩ := h
  let d : 𝟙_ SSet ⟶ Mapped y q := {
    app t _ := read y q (c.app t PUnit.unit)
    naturality := by
      intro t s φ
      funext _
      have e : c.app s PUnit.unit = (Inc y q).map (revMap φ) (c.app t PUnit.unit) :=
        congrFun (c.naturality (revMap φ)) PUnit.unit
      exact (congrArg (read y q) e).trans ((read_map y q _ _).trans (by
        rw [show revMap (revMap φ) = φ from congrArg Quiver.Hom.op (turn_turn (arr φ.unop))]; rfl)) }
  let W : Mapped y q ⊗ I ⟶ Mapped y q := {
    app t x := read y q (H.app t (write y q x.1,revTime x.2))
    naturality := by
      intro t s φ
      funext x
      change read y q (H.app s (write y q ((Mapped y q).map φ x.1),revTime (I.map φ x.2))) = _
      rw [write_map,revTime_map]
      refine (congrArg (read y q) (congrFun (H.naturality (revMap φ))
        (write y q x.1,revTime x.2))).trans ((read_map y q _ _).trans ?_)
      rw [show revMap (revMap φ) = φ from congrArg Quiver.Hom.op (turn_turn (arr φ.unop))]
      rfl }
  exact ⟨d,W,fun t x => congrArg (read y q) (congrFun (NatTrans.congr_app h₁ t) (write y q x)),
    fun t x => congrArg (read y q) (congrFun (NatTrans.congr_app h₀ t) (write y q x))⟩

theorem backward (h : Shrinks (Mapped y q)) : contracts (Inc y q) := by
  obtain ⟨c,H,h₀,h₁⟩ := h
  let d : 𝟙_ SSet ⟶ Inc y q := {
    app t _ := write y q (c.app t PUnit.unit)
    naturality := by
      intro t s φ
      funext _
      have e : c.app s PUnit.unit = (Mapped y q).map (revMap φ) (c.app t PUnit.unit) :=
        congrFun (c.naturality (revMap φ)) PUnit.unit
      exact (congrArg (write y q) e).trans ((write_map y q _ _).trans (by
        rw [show revMap (revMap φ) = φ from congrArg Quiver.Hom.op (turn_turn (arr φ.unop))]; rfl)) }
  let W : Inc y q ⊗ I ⟶ Inc y q := {
    app t x := write y q (H.app t (read y q x.1,revTime x.2))
    naturality := by
      intro t s φ
      funext x
      change write y q (H.app s (read y q ((Inc y q).map φ x.1),revTime (I.map φ x.2))) = _
      rw [read_map,revTime_map]
      refine (congrArg (write y q) (congrFun (H.naturality (revMap φ))
        (read y q x.1,revTime x.2))).trans ((write_map y q _ _).trans ?_)
      rw [show revMap (revMap φ) = φ from congrArg Quiver.Hom.op (turn_turn (arr φ.unop))]
      rfl }
  refine ⟨d,W,?_,?_⟩ <;> apply NatTrans.ext <;> funext t x
  · exact congrArg (write y q) (h₁ t (read y q x))
  exact congrArg (write y q) (h₀ t (read y q x))

theorem terminal_retract [SSet.Quasicategory X] (r : X _⦋0⦌)
    (a : X _⦋2⦌) (h : X.δ 1 a = X.σ 0 q) (e : X.δ 1 (X.δ 2 a) = q)
    (l : X.δ 1 (X.δ 0 a) = r) (v : X.δ 0 (X.δ 0 a) = q)
    (hr : RightInitial (X := reverse X) r) : RightInitial (X := reverse X) q :=
  ⟨hr.1,fun z => backward (X := X) z q
    (retract (out_left (X := X) z) a h e l v (forward (X := X) z r (hr.2 z)))⟩

end GLCFoundations.Cylinder
