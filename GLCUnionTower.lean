import GLCLayerTest
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Union
open scoped Classical
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {S K X Y : SSet.{u}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

/-- Increasing subcomplexes with simplexwise union K. -/
structure Tower (K : SSet.{u}) where
  dom : ℕ → K.Subcomplex
  mono : Monotone dom
  exhaust : ∀ t (z : K.obj t), ∃ i, z ∈ (dom i).obj t

namespace Tower
variable (T : Tower K) (d : K ⟶ S)
abbrev part (i : ℕ) := (T.dom i).ι ≫ d
abbrev U (i : ℕ) := under (T.part d i)
abbrev view (i : ℕ) : under d ⟶ T.U d i := restrict (T.dom i).ι rfl
abbrev inc (i : ℕ) := Subpresheaf.homOfLe (T.mono (Nat.le_succ i))
abbrev step (i : ℕ) : T.U d (i+1) ⟶ T.U d i := restrict (T.inc i) rfl

@[ext] structure Family (T : Tower K) (d : K ⟶ S) (n : ℕ) where
  atStage : ∀ i, T.U d i _⦋n⦌
  compat : ∀ i, (T.step d i).app _ (atStage (i+1)) = atStage i

def families : SSet.{u} where
  obj t := Family T d t.unop.len
  map {r t} θ x := ⟨fun i => (T.U d i).map θ (x.atStage i),
    fun i => (FunctorToTypes.naturality _ _ (T.step d i) θ _).trans
      (congrArg ((T.U d i).map θ) (x.compat i))⟩
  map_id _ := by funext x; exact Family.ext (funext fun i => FunctorToTypes.map_id_apply (T.U d i) _)
  map_comp θ ψ := by
    funext x
    exact Family.ext (funext fun i => FunctorToTypes.map_comp_apply (T.U d i) θ ψ _)

def read : under d ⟶ T.families d where
  app _ x := ⟨fun i => (T.view d i).app _ x,fun _ => rfl⟩
  naturality _ _ _ := rfl

variable {T d} (x : Family T d n)

theorem Family.tip_eq (i : ℕ) : (x.atStage i).tip = (x.atStage 0).tip := by
  induction i with
  | zero => rfl
  | succ i ih => exact (congrArg ConeData.tip (x.compat i)).trans ih

theorem Family.agree {i j : ℕ} (h : i ≤ j) {a : K.obj t}
    (p : a ∈ (T.dom i).obj t) (q : a ∈ (T.dom j).obj t) :
    (x.atStage i).cells.app t ⟨a,p⟩ = (x.atStage j).cells.app t ⟨a,q⟩ := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    refine (ih (T.mono ‹i ≤ j› _ p)).trans ?_
    exact congrArg (fun z : ConeData (T.part d j) n =>
      z.cells.app t ⟨a,T.mono ‹i ≤ j› _ p⟩) (x.compat j).symm

def Family.cell (a : K.obj t) : (mixed S n).obj t :=
  (x.atStage (T.exhaust t a).choose).cells.app t ⟨a,(T.exhaust t a).choose_spec⟩

theorem Family.cell_eq {i : ℕ} {a : K.obj t} (p : a ∈ (T.dom i).obj t) :
    x.cell a = (x.atStage i).cells.app t ⟨a,p⟩ := by
  rcases le_total (T.exhaust t a).choose i with h|h
  · exact x.agree h _ p
  exact (x.agree h p _).symm

def Family.glue : ConeData d n where
  tip := (x.atStage 0).tip
  cells := {
    app _ a := x.cell a
    naturality i j θ := by
      funext a
      obtain ⟨l,p⟩ := T.exhaust i a
      change x.cell (K.map θ a) = (mixed S n).map θ (x.cell a)
      rw [x.cell_eq ((T.dom l).map θ p),x.cell_eq p]
      exact congrFun ((x.atStage l).cells.naturality θ) ⟨a,p⟩ }
  base := by
    apply NatTrans.ext
    funext t a
    obtain ⟨l,p⟩ := T.exhaust t a
    change (diagram S n).app t (x.cell a) = _
    rw [x.cell_eq p]
    exact congrFun (NatTrans.congr_app (x.atStage l).base _) ⟨a,p⟩
  tail := by
    apply NatTrans.ext
    funext t a
    obtain ⟨l,p⟩ := T.exhaust t a
    change (apex S n).app t (x.cell a) = _
    rw [x.cell_eq p]
    exact (congrFun (NatTrans.congr_app (x.atStage l).tail _) ⟨a,p⟩).trans (x.tip_eq l)
end Tower
end GLCFoundations.CoherentNerve.Cocones.Assembly.Union
