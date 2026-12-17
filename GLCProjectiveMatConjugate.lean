import GLCProjectiveMatAction
import GLCProjectiveMatBracket

/-! The entrywise action is genuine conjugation by invertible constant cochains. It preserves the ordered cup and its graded commutator. -/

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

theorem const_entry (a : Mat k) (i j : Fin 2) :
    sectionMap k a i j = a i j • Cup.includeModes k 1 := by
  rw [section_apply, inc_entry, ← map_smul]
  exact congrArg (Cup.includeModes k) (Algebra.algebraMap_eq_smul_one (a i j))

theorem const_left (a : Mat k) (x : Cochains k) : star k (sectionMap k a) x = left k a x := by
  apply Matrix.ext
  intro i j
  rw [entry, const_entry, const_entry, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, (Cup.unit k _).1, (Cup.unit k _).1]
  rfl

theorem const_right (x : Cochains k) (a : Mat k) :
    star k x (sectionMap k a) = right k x a := by
  apply Matrix.ext
  intro i j
  rw [entry, const_entry, const_entry, map_smul, map_smul, (Cup.unit k _).2, (Cup.unit k _).2]
  rfl

theorem section_mul (a b : Mat k) :
    star k (sectionMap k a) (sectionMap k b) = sectionMap k (a*b) := by
  rw [section_apply, section_apply, section_apply, map_mul, include_mul]

theorem section_one (x : Cochains k) :
    star k (sectionMap k 1) x = x ∧ star k x (sectionMap k 1) = x := by
  rw [const_left, const_right]
  constructor <;> apply Matrix.ext <;> intro i j
  · fin_cases i <;> simp [left, Matrix.one_apply]
  · fin_cases j <;> simp [right, Matrix.one_apply]

theorem conjugate (g : GLtwo k) (x : Cochains k) :
    act k g x = star k (sectionMap k g.val) (star k x (sectionMap k g.inv)) := by
  rw [← assoc, const_right, const_left]
  rfl

theorem act_one (x : Cochains k) : act k 1 x = x := by
  rw [conjugate]
  change star k (sectionMap k 1) (star k x (sectionMap k 1)) = _
  rw [(section_one k x).2, (section_one k x).1]

theorem act_comp (g h : GLtwo k) (x : Cochains k) :
    act k (g*h) x = act k g (act k h x) := by
  rw [conjugate, conjugate, conjugate]
  change star k (sectionMap k (g.val*h.val)) (star k x (sectionMap k (h.inv*g.inv))) = _
  simp only [← section_mul, assoc]

theorem act_star (g : GLtwo k) (x y : Cochains k) :
    act k g (star k x y) = star k (act k g x) (act k g y) := by
  simp only [conjugate, assoc]
  rw [← assoc k (sectionMap k g.inv) (sectionMap k g.val), section_mul, g.inv_val,
    (section_one k _).1]

theorem act_bracket (g : GLtwo k) (m n : ℕ) (x y : Cochains k) :
    act k g (bracket k m n x y) = bracket k m n (act k g x) (act k g y) := by
  change act k g (star k x y - (-1 : k)^(m*n) • star k y x) = _
  rw [act_sub, act_smul, act_star, act_star]
  rfl

end
end GLC1.ProjectiveLine.MatCup
