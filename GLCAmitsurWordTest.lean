import GLCAmitsurWordMap
import GLCAmitsurBarLinearRangeTest

/-! A degree-one total cochain supported in the fourth column on the
nonsplit Gaussian cover. Only the negative first tail hits the support. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWordTest
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open GLCAmitsurWord GLCAmitsurWord.Word GLCAmitsurGaussian
  GLCAmitsurNaturalityTriple.Test
attribute [local instance] cover_nontrivial cover_flat

def spaced : ∀ {i j}, Word i j → Bool
  | _, _, nil _ => true
  | i, _, @cons _ p _ _ w => decide (i.len ≠ p.len) && spaced w

def nextSize : ∀ {i j}, Word i j → ℕ
  | _, _, nil _ => 0
  | _, _, @cons _ p _ _ _ => p.len

def hit (w : Word i j) : Bool :=
  spaced w && decide (len w = 4 ∧ i.len = 1 ∧ nextSize w = 2)

def input : Rows B disks disks :=
  fun _ j w => if hit w then post (unitAt B disks j) bump else 0

theorem normalized (i : SimplexCategory) : Normal (input i) := by
  intro j w d
  have h : spaced w = false := by
    induction d with
    | first => simp [spaced]
    | later _ _ ih => simp [spaced, ih]
  simp [input, hit, h]

theorem degree (i : SimplexCategory) : Fits 1 (input i) := by
  intro j w m n e
  unfold input
  split
  next h =>
    have a : len w = 4 := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).1
    have b : ¬(m = 3 ∧ n = 0) := by omega
    change bump m n ≫ _ = 0
    rw [bump, if_neg b, Limits.zero_comp]
  · rfl

theorem valid : Admissible 0 (mapK coeff (extendRows input)) :=
  mapK_ok coeff (d := 1) (extend_ok normalized degree)

def path : Word ⦋1⦌ ⦋0⦌ :=
  cons (SimplexCategory.const ⦋1⦌ ⦋3⦌ 0)
    (cons (SimplexCategory.const ⦋3⦌ ⦋5⦌ 0)
      (cons (SimplexCategory.const ⦋5⦌ ⦋0⦌ 0) (nil _)))

theorem evaluate (w : Word i (T j)) :
    post (GLCAmitsurBarLinear.discard coeff disks j) (input i _ w) =
      if hit w then post (unitAt B disks j) bump else 0 := by
  unfold input
  split
  · funext m n
    change (bump m n ≫ gen B disks (T j) n) ≫ lowerLin coeff disks n j = _
    rw [← gen_op B disks (tail j) n, Category.assoc, Category.assoc]
    change bump m n ≫ gen B disks j n ≫ op B disks n (tail j) ≫ lowerLin coeff disks n j = _
    rw [lower_section coeff coeff_one, Category.comp_id]
    rfl
  · exact map_zero _

theorem negative :
    K coeff input _ _ path = -post (unitAt B disks ⦋0⦌) bump := by
  simp only [K, Pi.sub_apply, path, prism, insertAt, stretch, prefixRow, evaluate]
  simp [hit, spaced, nextSize, raise, len, T]

def readBack (x : Entries disks (stage B disks ⦋0⦌)) : Entries disks disks :=
  post (leaveLin coeff disks) x

theorem back (x : Entries disks disks) :
    readBack (post (unitAt B disks ⦋0⦌) x) = x := by
  funext m n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change (coeff 1 • (1 : ℚ)) • x m n y = x m n y
  rw [coeff_one, one_smul, one_smul]

theorem signed_test :
    let y := readRows (mapK coeff (extendRows input))
    readBack (y _ _ path) 3 0 = -𝟙 (disks.X 0) ∧
      readBack (signed false (y _) _ path) 2 0 = 𝟙 (disks.X 0) ∧
      readBack (signed false (y _) _ path) 3 1 = 𝟙 (disks.X 0) := by
  simp only [mapK, read_extend, signed, negative]
  have e : axis (X := disks) (Y := stage B disks ⦋0⦌) false (len path) =
      -vertical true := rfl
  rw [e, LinearMap.neg_apply, map_neg, neg_neg, vert_post, back]
  have b : readBack (-post (unitAt B disks ⦋0⦌) bump) = -bump :=
    (map_neg (post (leaveLin coeff disks)) _).trans (congrArg Neg.neg (back bump))
  rw [b]
  exact ⟨rfl, odd_sign⟩

theorem wrong_sign :
    readBack (readRows (mapK coeff (extendRows input)) _ _ path) 3 0 ≠ 𝟙 (disks.X 0) ∧
    readBack (readRows (mapK coeff (extendRows input)) _ _ path) 3 0 ≠ 0 := by
  rw [signed_test.1]
  constructor <;> intro h <;> have e := congrArg (fun z => z (1 : ℚ)) h
  · change -(1 : ℚ) = 1 at e
    norm_num at e
  · change -(1 : ℚ) = 0 at e
    norm_num at e

/-- Same words in the opposite order of the two operators. The term
from K after the vertical differential cancels both entries above. -/
theorem opposite :
    let z := readBack (K coeff (fun i => signed true (input i)) _ _ path)
    z 2 0 = -𝟙 (disks.X 0) ∧ z 3 1 = -𝟙 (disks.X 0) := by
  have h := signed_test.2
  simp only [mapK, read_extend] at h
  rw [K_signed]
  simp only [readBack, Pi.neg_apply, map_neg] at *
  exact ⟨congrArg Neg.neg h.1, congrArg Neg.neg h.2⟩

theorem identity :
    mapD false (mapK coeff (extendRows input)) + mapK coeff (mapD true (extendRows input)) =
      extendRows input := by
  refine (homotopy coeff coeff_one true (legal input)).trans ?_
  suffices residual coeff (extendRows input) = 0 by rw [this, sub_zero]
  funext i j w m n
  cases w with
  | cons => rfl
  | nil => simp [residual, read_extend, input, hit, len, prolong_zero]

end
end GLCAmitsurWordTest
