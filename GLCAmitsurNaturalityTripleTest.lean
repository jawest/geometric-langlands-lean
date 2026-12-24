import GLCAmitsurNaturalityTriple
import GLCAmitsurNaturalityCellTest

/-! Nonzero binary choices with identical lower data on the rational cover. -/
open CategoryTheory Simplicial
namespace GLCAmitsurNaturalityTriple.Test
open GLCAmitsurCohomologyRows GLCAmitsurNaturalityCell GLCAmitsurNaturalityCell.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

/-- Each binary witness has its own scalar, with both unit faces normalized. -/
structure Coefficient where
  val : ℕ → ℕ → ℕ → ℚ
  left : ∀ i j, val i i j = 0
  right : ∀ i j, val i j j = 0

variable (w : Coefficient) {i j k l : SimplexCategory}

/-- Use the nonzero dimension-difference naturality paths of the preceding test.
Their binary equations admit many witnesses because the differential is zero. -/
def choices : Binary (weighted lengths) where
  face := fun {i j k} a b => {
    hom := fun m n => if n+2 = m then w.val i.len j.len k.len • (D.map (a ≫ b)).f m else 0
    zero := fun _ _ h => if_neg h
    comm := by
      intro q
      have e := (triangle_test lengths a b).mp (lengths_fill a b)
      rw [pasted_read, short_read, e, stage_zero, stage_zero]
      simp }

theorem face_read (a : i ⟶ j) (b : j ⟶ k) (q : ℕ) :
    ((choices w).face a b).hom (q+2) q =
      w.val i.len j.len k.len • (D.map (a ≫ b)).f (q+2) := if_pos rfl

def alternating (i j k l : ℕ) :=
  w.val j k l - w.val i k l + w.val i j l - w.val i j k

theorem defect_read (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) (q : ℕ) :
    defect (choices w) a b c (q+2) q =
      alternating w i.len j.len k.len l.len • (D.map (a ≫ b ≫ c)).f (q+2) := by
  simp only [defect, face_read, alternating, Linear.comp_smul, Linear.smul_comp,
    Functor.map_comp, HomologicalComplex.comp_f, Category.assoc, sub_smul, add_smul]
  rfl

/-- On this actual mapping family the ternary equation is equivalent to
the alternating scalar equation, even allowing any degree −3 filler. -/
theorem test (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) :
    Nonempty (Tetrahedron (choices w) a b c) ↔ alternating w i.len j.len k.len l.len = 0 := by
  constructor
  · rintro ⟨e⟩
    have h := e.comm 0
    rw [defect_read, dThree, stage_zero, stage_zero, Limits.comp_zero, Limits.zero_comp,
      add_zero] at h
    have hn : (D.map (a ≫ b ≫ c)).f 2 ≠ 0 := operator_nonzero (a ≫ b ≫ c)
    exact smul_left_injective ℚ hn (h.trans (zero_smul _ _).symm)
  · intro hz
    refine ⟨⟨fun _ _ => 0, fun _ _ _ => rfl, ?_⟩⟩
    intro q
    rw [defect_read, hz]
    simp [dThree]

/-- The coboundary of a normalized scalar on individual arrows. -/
def coboundary (f : ℕ → ℕ → ℚ) (hf : ∀ i, f i i = 0) : Coefficient where
  val i j k := f i j + f j k - f i k
  left i j := by simp [hf]
  right i j := by simp [hf]

theorem coboundary_fills (f : ℕ → ℕ → ℚ) (hf : ∀ i, f i i = 0)
    (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) :
    Nonempty (Tetrahedron (choices (coboundary f hf)) a b c) := by
  apply (test _ a b c).mpr
  dsimp [alternating, coboundary]
  abel

def unitFaces := coboundary (fun i j => if i = j then 0 else 1) (fun _ => if_pos rfl)

/-- Change the sign only for binary witnesses starting at the vertex stage. -/
def flipped : Coefficient where
  val i j k := if i = 0 then -unitFaces.val i j k else unitFaces.val i j k
  left i j := by simp [unitFaces.left]
  right i j := by simp [unitFaces.right]

open SimplexCategory (δ)
local notation "α" => δ (n := 0) 0
local notation "β" => δ (n := 1) 0
local notation "γ" => δ (n := 2) 0

theorem short_value {i j k : ℕ} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    unitFaces.val i j k = 1 := by simp [unitFaces, coboundary, ij, jk, ik]

theorem nonzero_face : ((choices unitFaces).face α β).hom 2 0 ≠ 0 := by
  rw [face_read unitFaces α β 0, short_value (by decide) (by decide) (by decide), one_smul]
  exact operator_nonzero (α ≫ β)

theorem fills : Nonempty (Tetrahedron (choices unitFaces) α β γ) :=
  coboundary_fills _ _ _ _ _

theorem obstructed : ¬ Nonempty (Tetrahedron (choices flipped) α β γ) := by
  intro e
  have h := (test flipped α β γ).mp e
  change alternating flipped 0 1 2 3 = 0 at h
  simp only [alternating, flipped, Nat.one_ne_zero, ↓reduceIte] at h
  rw [short_value (by decide) (by decide) (by decide),
      short_value (by decide) (by decide) (by decide),
      short_value (by decide) (by decide) (by decide),
      short_value (by decide) (by decide) (by decide),
      sub_add_cancel, sub_eq_zero] at h
  exact (by decide : (1 : ℚ) ≠ -1) h

theorem no_change : ¬ Nonempty (Change (choices flipped) (choices unitFaces)) := by
  rintro ⟨z⟩
  exact obstructed ((transport_iff _ α β γ z).mpr fills)

/-! Test the internal sign independently of the four-face sign. -/

local notation "V" => ModuleCat.of ℚ ℚ

/-- Two identity differentials, in degrees 0 and 2. -/
def disks : Complex ℚ := CochainComplex.of (fun _ => V)
  (fun n => if n = 0 ∨ n = 2 then 𝟙 V else 0) (by
    intro n
    dsimp only
    split_ifs <;> first | omega | simp)

def bump : Entries disks disks :=
  fun m n => if m = 3 ∧ n = 0 then 𝟙 V else 0

/-- Both nonzero entries of the degree −2 correction are +1. Replacing
the plus in dThree by a minus would reverse the first one. -/
theorem odd_sign : dThree bump 2 0 = 𝟙 V ∧ dThree bump 3 1 = 𝟙 V := by
  have d00 : disks.d 0 0 = 0 := disks.shape 0 0 (by decide)
  have d23 : disks.d 2 3 = 𝟙 V := by
    unfold disks
    rw [show (3 : ℕ) = 2 + 1 from rfl, CochainComplex.of_d]
    exact if_pos (Or.inr rfl)
  have d01 : disks.d 0 1 = 𝟙 V := by
    unfold disks
    rw [show (1 : ℕ) = 0 + 1 from rfl, CochainComplex.of_d]
    exact if_pos (Or.inl rfl)
  constructor
  · change bump 2 0 ≫ disks.d 0 0 + disks.d 2 3 ≫ bump 3 0 = 𝟙 V
    rw [d00, d23]
    simp [bump]
    exact Category.id_comp (𝟙 V)
  · change bump 3 0 ≫ disks.d 0 1 + disks.d 3 4 ≫ bump 4 1 = 𝟙 V
    rw [d01]
    simp [bump]
    exact Category.id_comp (𝟙 V)

/-- A second test on the constant cosimplicial diagram of disks. -/
abbrev constant := (Functor.const SimplexCategory).obj disks

def trivialPaths : Squares constant constant (fun i => 𝟙 (constant.obj i)) where
  path _ := Homotopy.ofEq (by simp)
  unit _ _ _ := rfl

def blank : Binary trivialPaths where
  face a b := {
    hom := fun _ _ => 0
    zero := fun _ _ _ => rfl
    comm := fun q => by
      rw [paste_hom]
      simp [trivialPaths] }

def blankFill : Tetrahedron blank α β γ where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm q := by simp [defect, blank, dThree]

/-- Perturb only the first exterior face of the test triple. -/
def oneFace : Adjustment constant constant where
  hom := fun {i j k} _ _ m n =>
    if i.len = 1 ∧ j.len = 2 ∧ k.len = 3 then bump m n else 0
  zero := by
    intro i j k _ _ m n h
    dsimp only [bump]
    split_ifs <;> first | rfl | omega

/-- The new binary map has both detected entries and the explicit
transported ternary map is nonzero in bidegree (3,0). -/
theorem actual_transport :
    ((adjust blank oneFace).face β γ).hom 2 0 = 𝟙 V ∧
    ((adjust blank oneFace).face β γ).hom 3 1 = 𝟙 V ∧
    (adjustTetrahedron blank α β γ oneFace blankFill).hom 3 0 = 𝟙 V := by
  constructor
  · change dThree bump 2 0 + 0 = 𝟙 V
    exact (add_zero _).trans odd_sign.1
  constructor
  · change dThree bump 3 1 + 0 = 𝟙 V
    exact (add_zero _).trans odd_sign.2
  · change (𝟙 V ≫ 𝟙 V - 0 + 0 - (0 : V ⟶ V) ≫ 𝟙 V) + 0 = 𝟙 V
    simp

end
end GLCAmitsurNaturalityTriple.Test
