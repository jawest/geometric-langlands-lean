import GLCAmitsurCanonicalTracks

/-! Opposite nonzero degree −1 classes on the two-sheeted rational cover. -/
open CategoryTheory
namespace GLCAmitsurCanonicalTracks.Test
open GLCAmitsurCohomologyRows
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

/-- A copy of ℚ in each nonnegative degree. -/
def lines : Complex ℚ := CochainComplex.of (fun _ => ModuleCat.of ℚ ℚ)
  (fun _ => 0) (by intro n; simp)

theorem d_zero (i j : ℕ) : lines.d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    exact CochainComplex.of_d _ _ _ _
  · exact lines.shape i j h

/-- A loop at the zero map whose first degree-lowering entry is multiplication by a. -/
def loop (a : ℚ) : Homotopy (0 : lines ⟶ lines) 0 where
  hom i j := if j + 1 = i then a • 𝟙 (ModuleCat.of ℚ ℚ) else 0
  zero i j h := if_neg h
  comm i := by
    dsimp [dNext, prevD]
    simp [d_zero]

/-- The two paths have identical endpoints but even a compatible secondary
homotopy between them is impossible unless the scalars are equal. -/
theorem distinguish (a b : ℚ)
    (h : TrackBoundary (B := ℚ × ℚ) (trackEquiv (loop a)) (trackEquiv (loop b))) : a = b := by
  obtain ⟨r, _, hr⟩ := (boundary_iff _ _).mp h
  have e := hr 0
  rw [d_zero, d_zero, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp,
    sub_zero, sub_eq_zero] at e
  change a • 𝟙 (ModuleCat.of ℚ ℚ) = b • 𝟙 (ModuleCat.of ℚ ℚ) at e
  have he := congrArg (fun z => z (1 : ℚ)) e
  change a * 1 = b * 1 at he
  simpa only [mul_one] using he

theorem signed :
    ¬ TrackBoundary (B := ℚ × ℚ) (trackEquiv (loop 1)) (trackEquiv (loop (-1))) :=
  fun h => (by decide : (1 : ℚ) ≠ -1) (distinguish _ _ h)

theorem nonzero :
    ¬ TrackBoundary (B := ℚ × ℚ) (trackEquiv (loop 1)) (trackEquiv (loop 0)) :=
  fun h => one_ne_zero (distinguish _ _ h)

end
end GLCAmitsurCanonicalTracks.Test
