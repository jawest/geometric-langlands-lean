import GLCTorusPerturbation

/-! # The stabilized total inverse and its telescoping sum -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
variable {k : Type u} [Field k]

variable {X Y : Double k} {f : X ⟶ Y} (s : ColumnData f)

def back (n : ℕ) : Grid Y →ₗ[k] Grid X := s.r.comp (iterateT s (n+1))

theorem back_along (n : ℕ) (x : Grid X) : back s n (along f x) = x := by
  rw [back, LinearMap.comp_apply, iterate_along, s.ri]

theorem along_back {n : ℕ} {x : Grid Y} (hx : On n x) :
    along f (back s n x) = iterateT s (n+1) x := by
  obtain ⟨y, hy⟩ := iterate_image s _ x (below_on hx)
  rw [back, LinearMap.comp_apply, hy, s.ri]

theorem back_comm {n : ℕ} {x : Grid Y} (hx : On n x) :
    D X (back s n x) = back s (n+1) (D Y x) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse s.r (along f) from s.ri)
  rw [← along_D, along_back s hx, along_back s (on_D hx), ← iterate_comm,
    stable s _ (below_on hx)]

def inverse (n : ℕ) : term Y n ⟶ term X n :=
  ModuleCat.ofHom ((back s n).restrict (p := diagonal Y n) (q := diagonal X n)
    (fun _ h => s.on_r (iterate_on s _ h)))

def inverseChain : total Y ⟶ total X :=
  CochainComplex.ofHom _ _ (differential_sq Y) _ _ (differential_sq X) (inverse s)
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (back_comm s x.property)))

theorem total_inverse : totalMap f ≫ inverseChain s = 𝟙 (total X) :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => Subtype.ext (back_along s n x.val))

def series : ℕ → Grid Y →ₗ[k] Grid Y
  | 0 => 0
  | n+1 => series n + s.h.comp (iterateT s n)

theorem series_succ (j : ℕ) (x : Grid Y) :
    series s (j+1) x = series s j x + s.h (iterateT s j x) := rfl

theorem series_on (j : ℕ) {n : ℕ} {x : Grid Y} (hx : On (n+1) x) :
    On n (series s j x) := by
  induction j with
  | zero => exact fun _ _ _ => rfl
  | succ j ih =>
    intro p q h
    rw [series_succ, Pi.add_apply, Pi.add_apply, ih p q h,
      s.on_h (iterate_on s j hx) p q h, add_zero]

theorem series_zero (j : ℕ) {x : Grid Y} (hx : On 0 x) : series s j x = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [series_succ, h_zero s (iterate_on s j hx), ih, add_zero]

theorem series_identity (j : ℕ) (x : Grid Y) :
    x = series s j (D Y x) + D Y (series s j x) + iterateT s j x := by
  induction j with
  | zero =>
    change x = 0 + D Y 0 + x
    rw [map_zero, add_zero, zero_add]
  | succ j ih =>
    rw [series_succ, series_succ, map_add, ← iterate_comm, iterate_succ, T_apply]
    conv_lhs => rw [ih]
    abel

theorem total_identity {n : ℕ} {x : Grid Y} (hx : On n x) :
    x = series s (n+2) (D Y x) + D Y (series s (n+1) x) + along f (back s n x) := by
  rw [series_succ, ← iterate_comm, ← along_back s hx, along_D, s.hi, add_zero,
    along_back s hx]
  exact series_identity s (n+1) x

end
end GLCTorusTotal
