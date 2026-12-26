import GLCJetSquareRead

/-! Orientation and nonlinearity at the rational point u = 2. -/
namespace GLCJet.SquareChart
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

def atTwo : B →+* ℚ :=
  LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 (by norm_num))

theorem atTwo_u : atTwo u = 2 := by simp [atTwo, u]

theorem atTwo_w : atTwo w = 1/4 := by
  have h := jacobian_map atTwo
  rw [atTwo_u] at h
  linear_combination h / 4

def sample (i : Fin 3) (z : J) := atTwo (coordinate i z)

local notation "j₀" => (0 : Fin 3)
local notation "j₁" => (1 : Fin 3)
local notation "j₂" => (2 : Fin 3)

theorem endpoint_at_two :
    atTwo (op j₀ u) = 2 ∧ atTwo (op j₁ u) = 1/4 ∧ atTwo (op j₂ u) = -1/64 := by
  norm_num [coordinate_value,atTwo_u,atTwo_w]

theorem read_monomial (i j : Fin 3) (b : B) :
    sample i (left b * dx^j.val) = if j.val = i.val then atTwo b else 0 := by
  rw [sample,coordinate_monomial]
  split <;> simp_all

theorem x_orientation :
    sample j₁ (right (chart x) - left (chart x)) = 1 ∧
    sample j₁ (left (chart x) - right (chart x)) = -1 := by
  have h : sample j₁ dx = 1 := by
    simpa using read_monomial j₁ j₁ 1
  refine ⟨h, ?_⟩
  rw [← neg_sub, ← show dx = right (chart x) - left (chart x) from rfl]
  unfold sample at *
  rw [map_neg,map_neg,h]

def linearized := left u + left w * dx

theorem linearized_read (i : Fin 3) :
    sample i linearized = (if 0 = i.val then 2 else 0) + (if 1 = i.val then 1/4 else 0) := by
  have h : linearized = left u * dx^(j₀).val + left w * dx^(j₁).val := by simp [linearized]
  have add (a b : J) : sample i (a+b) = sample i a + sample i b := by simp [sample]
  rw [h,add,read_monomial,read_monomial,atTwo_u,atTwo_w]
  rfl

theorem linearization_fails :
    sample j₀ linearized = sample j₀ (right u) ∧
    sample j₁ linearized = sample j₁ (right u) ∧
    sample j₂ linearized = 0 ∧ sample j₂ (right u) = -1/64 ∧
    linearized ≠ right u := by
  obtain ⟨h₀,h₁,h₂⟩ := endpoint_at_two
  change sample j₀ (right u) = 2 at h₀
  change sample j₁ (right u) = 1/4 at h₁
  change sample j₂ (right u) = -1/64 at h₂
  have hz : sample j₂ linearized = 0 := by norm_num [linearized_read]
  refine ⟨?_,?_,hz,h₂,?_⟩
  · rw [h₀]; norm_num [linearized_read]
  · rw [h₁]; norm_num [linearized_read]
  · intro h
    rw [h,h₂] at hz
    norm_num at hz

theorem wrong_square :
    sample j₂ (linearized ^ 2 - right (chart x)) = 1/16 := by
  have e : linearized ^ 2 - right (chart x) = left (w^2) * dx^(j₂).val := by
    have h := jacobian_map left.toRingHom
    change 2 * left u * left w = 1 at h
    have hx : right (chart x) = dx + (left u)^2 := by
      rw [dx,chart_x,map_pow,map_pow,sub_add_cancel]
    rw [hx,linearized,map_pow]
    change _ = _ * dx ^ 2
    linear_combination dx * h
  rw [e,read_monomial,if_pos rfl,map_pow,atTwo_w]
  norm_num

end
end GLCJet.SquareChart
