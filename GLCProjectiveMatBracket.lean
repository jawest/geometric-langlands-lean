import GLCProjectiveMatProduct

/-! The Koszul commutator on homogeneous cochains with explicit degrees. The differential on the ordered cup uses the same parity. -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

open TwoChart Forms Cech DeRham Sections
variable (k : Type u) [Field k]
local notation "H" => TrivSqZeroExt k k
local notation "C" => Cup.Cochains k

def Degree (m : ℕ) (x : Cochains k) : Prop := ∀ i j, Cup.Homogeneous k m (x i j)

theorem degree_add {m : ℕ} {x y : C} (hx : Cup.Homogeneous k m x)
    (hy : Cup.Homogeneous k m y) : Cup.Homogeneous k m (x + y) := by
  unfold Cup.Homogeneous at *
  rw [map_add]
  exact ⟨fun h => (congrArg₂ (· + ·) (hx.1 h) (hy.1 h)).trans (zero_add _),
    fun h => (congrArg₂ (· + ·) (hx.2.1 h) (hy.2.1 h)).trans (zero_add _),
    fun h => (congrArg₂ (· + ·) (hx.2.2 h) (hy.2.2 h)).trans (zero_add _)⟩

theorem degree_smul {m : ℕ} {x : C} (a : k) (hx : Cup.Homogeneous k m x) :
    Cup.Homogeneous k m (a • x) := by
  unfold Cup.Homogeneous at *
  rw [map_smul]
  exact ⟨fun h => (congrArg (a • ·) (hx.1 h)).trans (smul_zero _),
    fun h => (congrArg (a • ·) (hx.2.1 h)).trans (smul_zero _),
    fun h => (congrArg (a • ·) (hx.2.2 h)).trans (smul_zero _)⟩

theorem graded {m n : ℕ} {x y : Cochains k} (hx : Degree k m x) (hy : Degree k n y) :
    Degree k (m+n) (star k x y) :=
  fun i j => degree_add k (Cup.graded k (hx i 0) (hy 0 j)) (Cup.graded k (hx i 1) (hy 1 j))

theorem degree_parity {m : ℕ} {x : Cochains k} (hx : Degree k m x) :
    parity k x = (-1 : k)^m • x := by
  apply Matrix.ext
  intro i j
  change Cup.parity k (x i j) = (-1 : k)^m • x i j
  apply (Cup.read k).injective
  rw [Cup.read_parity, map_smul]
  have h := hx i j
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (Cup.read k (x i j)).1 = (-1 : k)^m • (Cup.read k (x i j)).1
    by_cases e : m = 0
    · rw [e, pow_zero, one_smul]
    rw [h.1 e, smul_zero]
  · change -(Cup.read k (x i j)).2.1 = (-1 : k)^m • (Cup.read k (x i j)).2.1
    by_cases e : m = 1
    · rw [e, pow_one, neg_one_smul]
    rw [h.2.1 e, smul_zero, neg_zero]
  · change (Cup.read k (x i j)).2.2 = (-1 : k)^m • (Cup.read k (x i j)).2.2
    by_cases e : m = 2
    · rw [e, neg_one_sq, one_smul]
    rw [h.2.2 e, smul_zero]

/-- On homogeneous inputs of degrees m,n. -/
def bracket (m n : ℕ) (x y : Cochains k) : Cochains k :=
  product k x y - (-1 : k)^(m*n) • product k y x

theorem bracket_degree {m n : ℕ} {x y : Cochains k} (hx : Degree k m x) (hy : Degree k n y) :
    Degree k (m+n) (bracket k m n x y) := by
  have e := graded k hy hx
  rw [add_comm] at e
  intro i j
  rw [bracket, sub_eq_add_neg, ← neg_smul, Matrix.add_apply, Matrix.smul_apply]
  exact degree_add k (graded k hx hy i j) (degree_smul k _ (e i j))

theorem sign_square (m : ℕ) : (-1 : k)^m * (-1 : k)^m = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem skew (m n : ℕ) (x y : Cochains k) :
    bracket k m n x y = -((-1 : k)^(m*n) • bracket k n m y x) := by
  rw [bracket, bracket, Nat.mul_comm n m, smul_sub, smul_smul, sign_square, one_smul, neg_sub]

theorem inc_bracket (m n : ℕ) (a b : Modes k) :
    bracket k m n (includeModes k a) (includeModes k b) =
    includeModes k (a*b - (-1 : k)^(m*n) • (b*a)) := by
  rw [map_sub, map_smul, include_mul, include_mul]
  rfl

end
end GLC1.ProjectiveLine.MatCup
