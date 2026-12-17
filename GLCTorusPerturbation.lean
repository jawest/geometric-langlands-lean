import GLCTorusTotal

/-! # Finite correction for a vertical deformation retraction

For a bicomplex map i, let r and h give a retraction for the signed
vertical differential. Neither has to commute with the horizontal maps.
The endomorphism T = 1 − hD − Dh commutes with the total differential.
Modulo the image of i it lowers the vertical bound by one.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
variable {k : Type u} [Field k]

variable {X Y : Double k} {f : X ⟶ Y}

def Below (n : ℕ) (x : Grid X) : Prop := ∀ p q, n ≤ q → x p q = 0

theorem below_on {n : ℕ} {x : Grid X} (hx : On n x) : Below (n+1) x :=
  fun p q h => hx p q (by omega)

theorem below_hor {n : ℕ} {x : Grid X} (hx : Below n x) : Below n (hor X x) := by
  intro p q h
  cases p with
  | zero => rfl
  | succ p => rw [hor_succ, hx p q h, map_zero]

structure ColumnData (f : X ⟶ Y) where
  r : Grid Y →ₗ[k] Grid X
  h : Grid Y →ₗ[k] Grid Y
  ri : ∀ x, r (along f x) = x
  hi : ∀ x, h (along f x) = 0
  deformation : ∀ x, x = h (ver Y x) + ver Y (h x) + along f (r x)
  on_r : ∀ {n} {x}, On n x → On n (r x)
  on_h : ∀ {n} {x}, On (n+1) x → On n (h x)
  drop : ∀ {n} {x}, Below (n+1) x → Below n (h x)

variable (s : ColumnData f)

def T : Grid Y →ₗ[k] Grid Y := LinearMap.id - (s.h.comp (D Y) + (D Y).comp s.h)

theorem T_apply (x : Grid Y) :
    T s x = x - (s.h (D Y x) + D Y (s.h x)) := rfl

theorem T_comm (x : Grid Y) : D Y (T s x) = T s (D Y x) := by
  rw [T_apply, T_apply, map_sub, map_add, D_sq, D_sq, map_zero, zero_add, add_zero]

theorem T_along (x : Grid X) : T s (along f x) = along f x := by
  rw [T_apply, along_D, s.hi, s.hi, map_zero, add_zero, sub_zero]

theorem below_zero {x : Grid Y} (hx : Below 0 x) : x = 0 :=
  funext fun p => funext fun q => hx p q (Nat.zero_le _)

theorem h_zero {x : Grid Y} (hx : On 0 x) : s.h x = 0 :=
  below_zero (s.drop (below_on hx))

theorem T_on {n : ℕ} {x : Grid Y} (hx : On n x) : On n (T s x) := by
  have hd := s.on_h (on_D hx)
  have dh : On n (D Y (s.h x)) := by
    cases n with
    | zero => rw [h_zero s hx, map_zero]; exact fun _ _ _ => rfl
    | succ n => exact on_D (s.on_h hx)
  intro p q h
  simp only [T_apply, Pi.sub_apply, Pi.add_apply, hx p q h, hd p q h, dh p q h,
    add_zero, sub_zero]

theorem T_drop {n : ℕ} {x : Grid Y} (hx : Below (n+1) x) :
    Below n (T s x - along f (s.r x)) := by
  have eq : T s x - along f (s.r x) = -(s.h (hor Y x) + hor Y (s.h x)) := by
    rw [T_apply, D, LinearMap.add_apply, LinearMap.add_apply, map_add]
    conv_lhs => lhs; lhs; rw [s.deformation x]
    abel
  rw [eq]
  intro p q h
  simp only [Pi.neg_apply, Pi.add_apply, s.drop (below_hor hx) p q h,
    below_hor (s.drop hx) p q h, add_zero, neg_zero]

def iterateT : ℕ → Grid Y →ₗ[k] Grid Y
  | 0 => LinearMap.id
  | n+1 => (T s).comp (iterateT n)

theorem iterate_succ (n : ℕ) (x : Grid Y) : iterateT s (n+1) x = T s (iterateT s n x) := rfl

theorem iterate_right (n : ℕ) (x : Grid Y) : iterateT s (n+1) x = iterateT s n (T s x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, ih, ← iterate_succ]

theorem iterate_along (n : ℕ) (x : Grid X) : iterateT s n (along f x) = along f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, ih, T_along]

theorem iterate_comm (n : ℕ) (x : Grid Y) : D Y (iterateT s n x) = iterateT s n (D Y x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, T_comm, ih, ← iterate_succ]

theorem iterate_on (j : ℕ) {n : ℕ} {x : Grid Y} (hx : On n x) :
    On n (iterateT s j x) := by
  induction j with
  | zero => exact hx
  | succ j ih => exact T_on s ih

theorem iterate_image (n : ℕ) (x : Grid Y) (hx : Below n x) :
    ∃ y, iterateT s n x = along f y := by
  induction n generalizing x with
  | zero => exact ⟨0, by rw [below_zero hx, map_zero, map_zero]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih _ (T_drop s hx)
    rw [map_sub, iterate_along, sub_eq_iff_eq_add] at hy
    exact ⟨y + s.r x, by rw [iterate_right, hy, map_add]⟩

theorem stable (n : ℕ) {x : Grid Y} (hx : Below n x) :
    iterateT s (n+1) x = iterateT s n x := by
  obtain ⟨y, hy⟩ := iterate_image s n x hx
  rw [iterate_succ, hy, T_along]

end
end GLCTorusTotal
