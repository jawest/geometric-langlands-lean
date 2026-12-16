import GLCSpectralCoproduct
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Infinite support in the localization

Transport the previous diagonal through the actual localization. The two
tests at n are the n-th projection and the zero linear map. They coincide
on all other summands but are distinguished by the diagonal. Thus it
cannot factor through a finite subcoproduct, even without equipping the
localization with a preadditive structure.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

open CategoryTheory.Limits

def strictSum (f : toSum k) : resolved k ⟶ points k :=
  ⟨f.val, by
    refine ⟨fun j x hx => ?_, fun x => ?_, fun x => ?_⟩
    · simpa only [add_zero] using f.property.1 j x hx
    · simpa only [sign, zpow_zero, one_smul] using f.property.2 x
    · have h := DFunLike.congr_fun (sum_closed k f) x
      simp only [homDiff, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        sign, zpow_zero, one_smul, LinearMap.zero_apply, sub_eq_zero] at h
      exact h.symm⟩

def testOut (K : Type u) [Field K] (n : ℕ) : points K ⟶ point K n :=
  ⟨Finsupp.lapply n, fun j _ hx => (shifted_degree n j _).mpr (hx n),
    fun _ => map_zero _, fun _ => map_zero _⟩

def testZero (K : Type u) [Field K] (n : ℕ) : points K ⟶ point K n :=
  ⟨0, fun _ _ _ => Submodule.zero_mem _, fun _ => (map_zero _).symm, fun _ => (map_zero _).symm⟩

theorem test_off (K : Type u) [Field K] {i n : ℕ} (h : i ≠ n) :
    pointIn K i ≫ testOut K n = pointIn K i ≫ testZero K n := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change Finsupp.single i x n = 0
  rw [Finsupp.single_apply, if_neg h]

universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

def diagonalArrow : L.obj (point k 0) ⟶ L.obj (points k) :=
  derivedEquiv L _ (Quotient.mk _ (strictSum (infiniteMap k)))

theorem detected_in_localization (n : ℕ) :
    diagonalArrow L ≫ L.map (testOut k n) ≠ diagonalArrow L ≫ L.map (testZero k n) := by
  intro h
  unfold diagonalArrow at h
  rw [← derived_naturality, ← derived_naturality] at h
  have e := (derivedEquiv L _).injective h
  have ht := Quotient.exact e
  have he := (trivial_homotopic (fun j => plain k (j+2*n)) _ _).mp ht
  have hv := DFunLike.congr_fun he (gen k n)
  change (infiniteMap k).val (gen k n) n = 0 at hv
  rw [infiniteMap, diagonal_gen, Finsupp.single_eq_same] at hv
  exact one_ne_zero hv

/-- Excludes factorization via any finite subcoproduct with its specified
legs to the countable coproduct. -/
theorem no_finite_factor (S : Finset ℕ)
    (t : Cofan (fun j : S => L.obj (point k j.val))) (ht : IsColimit t)
    (u : t.pt ⟶ L.obj (points k)) (hu : ∀ j, t.inj j ≫ u = L.map (pointIn k j.val))
    (q : L.obj (point k 0) ⟶ t.pt) : q ≫ u ≠ diagonalArrow L := by
  let n := S.sup id + 1
  have hn : n ∉ S := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  have he : u ≫ L.map (testOut k n) = u ≫ L.map (testZero k n) := by
    apply Cofan.IsColimit.hom_ext ht
    intro j
    have hj : j.val ≠ n := fun h => hn (h ▸ j.property)
    rw [← Category.assoc, ← Category.assoc, hu, ← L.map_comp, ← L.map_comp, test_off k hj]
  intro h
  apply detected_in_localization L n
  rw [← h, Category.assoc, Category.assoc, he]

/-- The direct sum of the shifted Hom spaces misses the previous
infinite-support class even after localization. -/
theorem derived_missed :
    ¬ ∃ s : finiteMaps k, derivedEquiv L _ (Quotient.mk _ (strictSum (comparison k s))) =
      diagonalArrow L := by
  rintro ⟨s,hs⟩
  exact missed k ⟨s, Quotient.exact ((derivedEquiv L _).injective hs)⟩

/-- In any preadditive model, the diagonal has no finite sum expression
in the actual coproduct legs. No additivity of L is assumed. -/
theorem no_finite_sum [Preadditive D] (S : Finset ℕ)
    (g : ∀ i, L.obj (point k 0) ⟶ L.obj (point k i)) :
    (∑ i ∈ S, g i ≫ L.map (pointIn k i)) ≠ diagonalArrow L := by
  let n := S.sup id + 1
  have hn : n ∉ S := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  intro h
  apply detected_in_localization L n
  rw [← h, Preadditive.sum_comp, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  have he : i ≠ n := fun e => hn (e ▸ hi)
  rw [Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, test_off k he]

end
end GLCSpectral
