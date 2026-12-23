import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import Mathlib.CategoryTheory.Category.Basic

/-! Typed chronological words in cofaces. Normalization uses the pinned
simplex insertion algorithm and preserves evaluation in any coface system. -/
open CategoryTheory
namespace GLCFaceWordNormal
open SimplexCategoryGenRel
universe u v
set_option autoImplicit false
set_option warningAsError true

inductive Word : ℕ → ℕ → Type
  | nil (n : ℕ) : Word n n
  | cons {n m : ℕ} (i : Fin (n+2)) (tail : Word (n+1) m) : Word n m

def slots {n m : ℕ} : Word n m → List ℕ
  | .nil _ => []
  | .cons i w => i.val :: slots w

theorem slots_injective {n m : ℕ} : Function.Injective (@slots n m) := by
  intro v w h
  induction v with
  | nil n =>
    cases w with
    | nil => rfl
    | cons i w => simp [slots] at h
  | cons a v ih =>
    cases w with
    | nil => simp only [slots, List.cons_ne_nil] at h
    | cons b w =>
      obtain ⟨hab, htail⟩ := List.cons.inj h
      have hab' : a = b := Fin.ext hab
      subst b
      rw [ih htail]

def append {n m p : ℕ} : Word n m → Word m p → Word n p
  | .nil _, w => w
  | .cons a w, v => .cons a (append w v)

def insert {n m : ℕ} (a : Fin (n+2)) : Word (n+1) m → Word n m
  | .nil _ => .cons a (.nil _)
  | .cons b w =>
    if h : a.val < b.val then
      .cons a (.cons b w)
    else
      .cons ⟨b.val, lt_of_le_of_lt (Nat.le_of_not_gt h) a.isLt⟩
        (insert a.succ w)

theorem slots_insert {n m : ℕ} (a : Fin (n+2)) (w : Word (n+1) m) :
    slots (insert a w) = simplicialInsert a.val (slots w) := by
  cases w with
  | nil => simp [insert, slots, simplicialInsert]
  | cons b w =>
    simp only [insert, slots, simplicialInsert]
    split_ifs
    · rfl
    · rw [slots, slots_insert a.succ w]
      rfl
termination_by sizeOf w
decreasing_by
  simp_wf
  rename_i hh _hlt
  rw [eq_of_heq hh]
  simp

def normalize {n m : ℕ} : Word n m → Word n m
  | .nil n => .nil n
  | .cons a w => insert a (normalize w)

theorem admissible_normalize {n m : ℕ} (w : Word n m) :
    IsAdmissible (n+1) (slots (normalize w)) := by
  induction w with
  | nil => exact IsAdmissible.nil _
  | cons a w ih =>
    rw [normalize, slots_insert]
    exact simplicialInsert_isAdmissible _ _ ih a.val a.isLt

structure System (C : Type u) [Category.{v} C] where
  obj : ℕ → C
  face (n : ℕ) (i : Fin (n+2)) : obj n ⟶ obj (n+1)
  comm (n : ℕ) (i j : Fin (n+2)) (h : i ≤ j) :
    face n i ≫ face (n+1) j.succ =
      face n j ≫ face (n+1) i.castSucc

variable {C : Type u} [Category.{v} C] (X : System C)

def eval {n m : ℕ} : Word n m → (X.obj n ⟶ X.obj m)
  | .nil _ => 𝟙 _
  | .cons a w => X.face _ a ≫ eval w

theorem eval_append {n m p : ℕ} (w : Word n m) (v : Word m p) :
    eval X (append w v) = eval X w ≫ eval X v := by
  induction w with
  | nil => simp only [append, eval, Category.id_comp]
  | cons a w ih => simp only [append, eval, ih, Category.assoc]

theorem eval_insert {n m : ℕ} (a : Fin (n+2)) (w : Word (n+1) m) :
    eval X (insert a w) = X.face n a ≫ eval X w := by
  cases w with
  | nil => simp [insert, slots, simplicialInsert, eval]
  | cons b w =>
    simp only [insert]
    split_ifs with hab
    · rfl
    · let b' : Fin (n+2) := ⟨b.val, lt_of_le_of_lt (Nat.le_of_not_gt hab) a.isLt⟩
      have hb : b'.castSucc = b := Fin.ext rfl
      have he := X.comm n b' a (show b'.val ≤ a.val from Nat.le_of_not_gt hab)
      simp only [eval, eval_insert a.succ w]
      rw [← Category.assoc, he, hb, Category.assoc]
termination_by sizeOf w
decreasing_by
  simp_wf
  rename_i hh
  rw [eq_of_heq hh]
  simp

theorem eval_normalize {n m : ℕ} (w : Word n m) :
    eval X (normalize w) = eval X w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [normalize, eval_insert, ih, eval]

def testWord : Word 0 3 := .cons 1 (.cons 0 (.cons 1 (.nil 3)))

theorem test_normal_slots : slots (normalize testWord) = [0,1,3] := by simp [testWord, normalize, insert, slots]; decide

end GLCFaceWordNormal
