import GLCSpectralHomQuasiIso

/-! # Postcomposition by the period and the polynomial variable are homotopic -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

variable (k : Type u) [Field k]

def periodT : Morph (hom (resolved k)) (hom (shiftedP k 1)) where
  f := advance (resolved k)
  degree j x h := by
    apply row_iff.mpr
    intro n
    change advance (resolved k) x n ∈ piece k (-2*n+j+2*1)
    rw [mul_one,add_assoc]
    exact row_iff.mp ((hom (resolved k)).two _ x h) n
  chain x := ((hom (resolved k)).commute x).symm
  linear _ := rfl

def strip : Seq (resolved k) →ₗ[k] Seq (shiftedP k 1) where
  toFun x n := sourceStrip k (x n)
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp

theorem strip_degree (x : Seq (resolved k)) (hx : x ∈ rows (resolved k) i) :
    strip k x ∈ rows (shiftedP k 1) (i-1) := by
  apply row_iff.mpr
  intro n
  change sourceStrip k (x n) ∈ piece k (-2*n+(i-1)+2*1)
  rw [show -2*(n:ℤ)+(i-1)+2*1 = -2*n+i+1 by omega]
  exact sourceStrip_degree k _ _ (row_iff.mp hx n)

theorem strip_d (x : P k) :
    d k (sourceStrip k x) + sourceStrip k (d k x) = step k x := by
  apply Finsupp.ext
  intro n
  exact epsStrip_law k (x (n+1))

theorem period_homotopy (x : Seq (resolved k)) :
    boundary (shiftedP k 1) (strip k x) + strip k (boundary (resolved k) x) =
      (post (periodMap k)).f x - (periodT k).f x := by
  funext n
  cases n with
  | zero =>
    rw [Pi.add_apply, boundary_zero, Pi.sub_apply]
    change d k (sourceStrip k (x 0)) + sourceStrip k (boundary (resolved k) x 0) =
      step k (x 0) - 0
    rw [boundary_zero, sub_zero]
    exact strip_d k _
  | succ n =>
    change d k (sourceStrip k (x (n+1))) - (ε : k[ε]) • sourceStrip k (x n) +
      sourceStrip k (d k (x (n+1)) - (ε : k[ε]) • x n) = step k (x (n+1)) - x n
    rw [map_sub, sub_add_sub_comm, strip_d, sourceStrip_law]

/-- The two vertical maps are quasi-isomorphisms. After augmentation the
square with T on the bottom commutes on every cycle in every degree. -/
theorem period_square (x : Seq (resolved k)) (hc : boundary (resolved k) x = 0) :
    (post (shiftedAug k 1)).f ((post (periodMap k)).f x) =
      action (hom (point k 0)) Polynomial.X ((post (augmentation k)).f x) := by
  have e := period_homotopy k x
  rw [hc, map_zero, add_zero] at e
  have h := congrArg (post (shiftedAug k 1)).f e
  erw [(post (shiftedAug k 1)).chain, map_sub] at h
  have z (y : Seq (point k 1)) : (hom (point k 1)).δ y = 0 := by
    funext n
    change (0:k) - 0 = 0
    rw [sub_zero]
  rw [z, eq_comm, sub_eq_zero] at h
  rw [action_X, h]
  exact ((post (augmentation k)).linear x)

theorem period_vertical :
    QuasiIso (induced (post (augmentation k))) ∧ QuasiIso (induced (post (shiftedAug k 1))) :=
  ⟨post_qis _ (augmentation_qis k),post_qis _ (shiftedAug_qis k 1)⟩

end
end GLCSpectral.Koszul
