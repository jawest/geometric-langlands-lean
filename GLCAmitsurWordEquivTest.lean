import GLCAmitsurWordNatural
import GLCAmitsurWordTest

/-! Product totalization controls over the nonsplit Gaussian cover. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWordEquivTest
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open GLCAmitsurWord GLCAmitsurWord.Word GLCAmitsurGaussian
  GLCAmitsurNaturalityTriple.Test GLCAmitsurWordTest
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Complex A}

attribute [local instance] cover_nontrivial cover_flat

def allLengths : Rows GLCAmitsurGaussian.B disks disks :=
  fun _ j w => if spaced w then post (unitAt GLCAmitsurGaussian.B disks j)
    (fun m n => if m = n + len w then 𝟙 (disks.X 0) else 0) else 0

theorem valid_all : Admissible 0 (extendRows allLengths) := by
  apply extend_ok
  · intro i j w d
    have h : spaced w = false := by
      induction d with
      | first => simp [spaced]
      | later _ _ ih => simp [spaced, ih]
    simp [allLengths, h]
  · intro i j w m n e
    have z : m ≠ n + len w := by omega
    unfold allLengths
    split <;> simp [post, z]

def unbounded : productPart GLCAmitsurGaussian.B disks disks 0 :=
  ⟨extendRows allLengths, valid_all⟩

theorem staircase (p : ℕ) :
    ∃ i, ∃ w : Word i ⦋0⦌, len w = p ∧ spaced w = true := by
  induction p with
  | zero => exact ⟨_, nil _, rfl, rfl⟩
  | succ p ih =>
    obtain ⟨i,w,h,z⟩ := ih
    refine ⟨_, cons (SimplexCategory.const (T i) i 0) w, ?_, ?_⟩
    · rw [len, h]
    · simp [spaced, T, z]

theorem every_column (p : ℕ) :
    ∃ i, ∃ w : Word i ⦋0⦌,  len w = p ∧ unbounded.val i ⦋0⦌ w p 0 ≠ 0 := by
  obtain ⟨i,w,h,z⟩ := staircase p
  refine ⟨i,w,h,?_⟩
  intro bad
  have r : readRows unbounded.val i ⦋0⦌ w p 0 = 0 := by
    change gen GLCAmitsurGaussian.B disks i p ≫ unbounded.val i ⦋0⦌ w p 0 = _
    rw [bad, Limits.comp_zero]
  change readRows (extendRows allLengths) i ⦋0⦌ w p 0 = 0 at r
  rw [read_extend, allLengths, if_pos z] at r
  have t := congrArg (fun v => v ≫ (leaveLin coeff disks).f 0) r
  simp only [Limits.zero_comp] at t
  change readBack (post (unitAt GLCAmitsurGaussian.B disks ⦋0⦌)
    (fun m n => if m = n + len w then 𝟙 (disks.X 0) else 0)) p 0 = 0 at t
  rw [back, h, Nat.zero_add, if_pos rfl] at t
  have u := congrArg (fun v => v (1 : ℚ)) t
  exact one_ne_zero (show (1 : ℚ) = 0 from u)

theorem no_finite_cut :
    ¬ ∃ N : ℕ, ∀ i j (w : Word i j), N < len w → unbounded.val i j w = 0 := by
  rintro ⟨N,h⟩
  obtain ⟨i,w,e,z⟩ := every_column (N+1)
  apply z
  rw [h i _ w (by omega)]
  rfl

/-- The same contraction equation applies to the element outside
every finite column cutoff. -/
theorem whole_product :
    let x := unbounded
    mapD true (mapK coeff x.val) + mapK coeff (mapD false x.val) =
      x.val - residual coeff x.val :=
  homotopy coeff coeff_one false valid_all.1

theorem signed_component :
    let x : productPart GLCAmitsurGaussian.B disks disks 1 :=
      ⟨extendRows input, extend_ok GLCAmitsurWordTest.normalized GLCAmitsurWordTest.degree⟩
    let y := (down coeff 1 0 rfl) x
    readBack (readRows y.val _ _ path) 3 0 = -𝟙 (disks.X 0) ∧
      readBack (readRows y.val _ _ path) 3 0 ≠ 0 :=
  ⟨signed_test.1, wrong_sign.2⟩

def gaussianEquiv : HomotopyEquiv (strictHom disks disks)
    (productHom GLCAmitsurGaussian.B disks disks) :=
  equivalence disks disks coeff coeff_one

end
end GLCAmitsurWordEquivTest
