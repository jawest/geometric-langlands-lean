import GLCWindowGlueTest
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.ApexNet
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open Span.Under (D drop D_face)
open Neighborhood (Window)
open Cylinder (Cell)
variable {K S P X : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

/-- All flags of filtered countable neighborhoods, including repetitions. -/
abbrev Index (K : SSet.{u+1}) : SSet.{u+1} := nerve (Window K)

def first (p : P ⟶ Index K) (z : P.obj t) : Window K := (p.app t z).obj 0

theorem step (p : P ⟶ Index K) (θ : t ⟶ s) (z : P.obj t) :
    first p z ≤ first p (P.map θ z) := by
  unfold first
  rw [FunctorToTypes.naturality]
  exact leOfHom ((p.app t z).map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))

def start (z : X _⦋n⦌) := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z

theorem start_zero (z : X _⦋0⦌) : start z = z := by
  unfold start
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i : 3; fin_cases i; rfl,
    op_id,FunctorToTypes.map_id_apply]

theorem first_start (p : P ⟶ Index K) (z : P _⦋n⦌) : first p (start z) = first p z := by
  unfold first start
  rw [FunctorToTypes.naturality]
  rfl

theorem start_face (z : X _⦋n+1⦌) (j : Fin (n+1)) :
    start (X.δ j.succ z) = start z := by
  change X.map _ (X.map _ z) = X.map _ z
  rw [← FunctorToTypes.map_comp_apply,← op_comp]
  apply congrArg (fun f : ⦋0⦌ ⟶ ⦋n+1⦌ => X.map f.op z)
  ext i : 3
  simp [SimplexCategory.δ, Fin.succAbove_of_castSucc_lt]

def tailShell (w : Shell X (n+1)) : Shell (D X) n where
  face j := w.face j.succ
  compat := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j h
      rw [D_face,D_face]
      exact w.compat i.succ j.succ (Fin.succ_le_succ_iff.mpr h)

/-- Initiality at the first vertex solves the whole boundary. -/
theorem fill {x : X _⦋0⦌} (h : Anchored x) (w : Shell X n)
    (b : ∀ j : Fin (n+1), start (w.face j.succ) = x) :
    ∃ a : X _⦋n+1⦌, start a = x ∧ w.Matches a := by
  cases n with
  | zero =>
    obtain ⟨a,e,g⟩ := h.edge (w.face 0)
    have q : w.face 1 = x := (start_zero _).symm.trans (b 0)
    refine ⟨a,(source_zero a).trans e,?_⟩
    intro j
    fin_cases j
    · exact g
    exact e.trans q.symm
  | succ n =>
    obtain ⟨a,e,g⟩ := h.fill (tailShell w) b (w.face 0)
      (fun j => (w.compat 0 j (Fin.zero_le _)).symm)
    have f (j : Fin (n+2)) : X.δ j.succ a = w.face j.succ := by
      have t := e j
      rw [D_face] at t
      exact t
    refine ⟨a,?_,Fin.cases g f⟩
    rw [← start_face (X := X) (n := n+1) a 0,f,b]

abbrev U (d : K ⟶ S) (i : Window K) := under (i.val.ι ≫ d)
abbrev cut (d : K ⟶ S) {i j : Window K} (h : i ≤ j) : U d j ⟶ U d i :=
  (WindowGlue.localCones d).res h

structure Local (d : K ⟶ S) where
  atW : ∀ i : Window K, U d i _⦋0⦌
  initial : ∀ i, IsColimitVertex _ (atW i)

variable {d : K ⟶ S}

theorem Local.at_eq (x : Local d) {i j k : Window K} (h : i ≤ j) (g : i ≤ k) (e : j = k) :
    (cut d h).app _ (x.atW j) = (cut d g).app _ (x.atW k) := by subst k; rfl

/-- A coherent comparison over part of a parametrized flag diagram.
The cone on a flag lives over its first window, with all restrictions
to smaller windows recorded to avoid transport along vertex equalities. -/
structure Draft (x : Local d) (p : P ⟶ Index K) where
  dom : P.Subcomplex
  val : ∀ {t} (z : P.obj t), z ∈ dom.obj t → ∀ i : Window K, i ≤ first p z → (U d i).obj t
  lower : ∀ {t} z (hz : z ∈ dom.obj t) {i j} (e : i ≤ j) (l : j ≤ first p z),
    (cut d e).app t (val z hz j l) = val z hz i (e.trans l)
  nat : ∀ {t s} (θ : t ⟶ s) z (hz : z ∈ dom.obj t) i (l : i ≤ first p z),
    val (P.map θ z) (dom.map θ hz) i (l.trans (step p θ z)) = (U d i).map θ (val z hz i l)
  base : ∀ (z : P _⦋0⦌) hz i (l : i ≤ first p z),
    val z hz i l = (cut d l).app _ (x.atW (first p z))

end GLCFoundations.ApexNet
