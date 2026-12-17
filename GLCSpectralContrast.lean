import GLCSpectralFreeLocalization
import GLCSpectralDerivedTest

/-!
# Free versus augmentation on the localized coproduct of k[2n]

Use the modules H⁰ to give additive coordinates on maps from the free
module. No preadditive structure on the localization is required.
Only this countable coproduct is tested.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

open scoped DirectSum
variable (K : Type u) [Field K]

theorem shifted_hzero_vanish (n : ℕ) (hn : n ≠ 0) (z : Hzero (point K n)) : z = 0 := by
  obtain ⟨x,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 _)) z
  have hx : x = 0 := Subtype.ext ((shifted_degree n 0 _).mp x.property.1 (by omega))
  rw [hx, Submodule.Quotient.mk_zero]

theorem points_supported (x : z0 (points K)) :
    Finsupp.single 0 (x.val 0) = x.val := by
  apply Finsupp.ext
  intro n
  by_cases h : n = 0
  · subst n; rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_apply, if_neg (Ne.symm h)]
    exact (x.property.1 n (by omega)).symm

theorem point_retract (x : Hzero (point K 0)) :
    hzeroMap (testOut K 0) (hzeroMap (pointIn K 0) x) = x := by
  obtain ⟨y,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 _)) x
  apply congrArg (Submodule.Quotient.mk (p := b0 (point K 0)))
  apply Subtype.ext
  exact Finsupp.single_eq_same

theorem points_retract (x : Hzero (points K)) :
    hzeroMap (pointIn K 0) (hzeroMap (testOut K 0) x) = x := by
  obtain ⟨y,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 _)) x
  apply congrArg (Submodule.Quotient.mk (p := b0 (points K)))
  exact Subtype.ext (points_supported K y)

abbrev freeSum := ⨁ n : ℕ, Hzero (point K n)

def freeIn (n : ℕ) := DirectSum.lof K ℕ (fun i => Hzero (point K i)) n

def freeComparison : freeSum K →ₗ[K] Hzero (points K) :=
  DirectSum.toModule K ℕ _ (fun n => hzeroMap (pointIn K n))

theorem freeComparison_in (n : ℕ) (x : Hzero (point K n)) :
    freeComparison K (freeIn K n x) = hzeroMap (pointIn K n) x :=
  DirectSum.toModule_lof K (φ := fun i => hzeroMap (pointIn K i)) n x

/-- The inverse reads coordinate zero. All other degree-zero cohomology
groups of these summands vanish. -/
def freeSumEquiv : freeSum K ≃ₗ[K] Hzero (points K) :=
  LinearEquiv.ofLinear (freeComparison K) ((freeIn K 0).comp (hzeroMap (testOut K 0)))
    (by
      apply LinearMap.ext
      intro x
      exact (freeComparison_in K 0 _).trans (points_retract K x))
    (by
      apply LinearMap.ext
      intro x
      change freeIn K 0 (hzeroMap (testOut K 0) (freeComparison K x)) = x
      induction x using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | of i z =>
        change freeIn K 0 (hzeroMap (testOut K 0) (freeComparison K (freeIn K i z))) =
          freeIn K i z
        by_cases h : i = 0
        · subst i; rw [freeComparison_in, point_retract]
        · rw [shifted_hzero_vanish K i h z]; simp)

universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

/-- In the localization, the comparison from the direct sum in
evaluation coordinates to maps into the actual coproduct. -/
def localizedFreeSum : freeSum k ≃ (L.obj (regular k) ⟶ L.obj (points k)) :=
  (freeSumEquiv k).toEquiv.trans (freeEquiv L (points k)).symm

theorem localizedFreeSum_leg (n : ℕ) (f : L.obj (regular k) ⟶ L.obj (point k n)) :
    localizedFreeSum L (freeIn k n (freeEquiv L _ f)) = f ≫ L.map (pointIn k n) := by
  apply (freeEquiv L _).injective
  rw [localizedFreeSum, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (freeComparison_in k n _).trans (eval_naturality L f (pointIn k n)).symm

theorem free_factor (f : L.obj (regular k) ⟶ L.obj (points k)) :
    ∃! g : L.obj (regular k) ⟶ L.obj (point k 0), g ≫ L.map (pointIn k 0) = f := by
  refine ⟨f ≫ L.map (testOut k 0), ?_, ?_⟩
  · apply (freeEquiv L _).injective
    change evalLocalized L _ = evalLocalized L _
    rw [eval_naturality, eval_naturality, points_retract]
  · intro g hg
    apply (freeEquiv L _).injective
    change evalLocalized L _ = evalLocalized L _
    rw [← hg, eval_naturality, eval_naturality, point_retract]

/-- Lift the regular augmentation to the cycle e₀ in P. -/
def unitLift : regular K ⟶ resolved K :=
  freeMap (X := resolved K) ⟨gen K 0, by simpa using gen_degree K 0, (d_gen K).1⟩

def regularAug : regular K ⟶ point K 0 := unitLift K ≫ augmentation K

theorem lift_unit : (unitLift K).val 1 = gen K 0 :=
  congrArg Subtype.val (freeMap_one (X := resolved K)
    ⟨gen K 0, by simpa using gen_degree K 0, (d_gen K).1⟩)

theorem regularAug_one : (regularAug K).val 1 = 1 := by
  change coeff K 0 ((unitLift K).val 1) = 1
  rw [lift_unit, coeff_gen]

theorem regularAug_apply (a : K[ε]) : (regularAug K).val a = aug K a := by
  rw [evaluate_formula (regularAug K) a, regularAug_one]
  change a.fst • (1 : K) + a.snd • (0 : K) = a.fst
  simp

/-- The infinite-support arrow from k becomes the zeroth leg when
precomposed with the free augmentation. -/
theorem diagonal_on_free :
    L.map (regularAug k) ≫ diagonalArrow L =
      L.map (regularAug k) ≫ L.map (pointIn k 0) := by
  have h : unitLift k ≫ strictSum (infiniteMap k) = regularAug k ≫ pointIn k 0 := by
    apply (unitCycles (points k)).injective
    apply Subtype.ext
    change (infiniteMap k).val ((unitLift k).val 1) = Finsupp.single 0 ((regularAug k).val 1)
    rw [lift_unit, regularAug_one, infiniteMap, diagonal_gen]
  rw [diagonalArrow, derivedEquiv_mk, show regularAug k = unitLift k ≫ augmentation k by rfl,
    L.map_comp, Category.assoc, ← Localization.isoOfHom_hom L (qis k) _ (augmentation_qis k),
    Iso.hom_inv_id_assoc, Localization.isoOfHom_hom, ← L.map_comp, ← L.map_comp, ← L.map_comp]
  exact congrArg L.map h

theorem diagonal_free_nonzero :
    freeEquiv L _ (L.map (regularAug k) ≫ diagonalArrow L) ≠ 0 := by
  rw [diagonal_on_free, ← L.map_comp, freeEquiv_map]
  intro he
  obtain ⟨t,_,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
  change (0 : ℕ →₀ k) = Finsupp.single 0 ((regularAug k).val 1) at ht
  rw [regularAug_one] at ht
  exact zero_ne_one ((DFunLike.congr_fun ht 0).trans Finsupp.single_eq_same)

end
end GLCSpectral
