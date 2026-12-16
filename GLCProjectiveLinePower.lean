import GLCProjectiveLineHorizontal

/-!
# Coefficient-preserving power maps of the glued two-chart scheme

For any natural exponent p use X ↦ X^p on both charts, fixing k.
In characteristic p this is the coordinate power map over k. Absolute
Frobenius would also raise coefficients to their p-th powers.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LaurentPolynomial (T invert)
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.Power
noncomputable section
universe u
open TwoChart Twist Forms Sections

variable (k : Type u) [Field k] (p : ℕ)
local notation "A₀" => Spec (CommRingCat.of k[X])
local notation "U₀" => Overlap.punctured k
local notation "W₀" => Scheme.Opens.toScheme U₀
local notation "L₀" => LaurentPolynomial k

/-- Multiply signed exponents by p, leaving coefficients fixed. -/
def laurent : L₀ →ₐ[k] L₀ :=
  AddMonoidAlgebra.mapDomainAlgHom k k
    (show ℤ →+ ℤ from ⟨⟨fun n => p * n, mul_zero _⟩, mul_add _⟩)

theorem laurent_T (n : ℤ) : laurent k p (T n) = T (p * n) :=
  Finsupp.mapDomain_single

theorem laurent_C (a : k) : laurent k p (LaurentPolynomial.C a) = LaurentPolynomial.C a :=
  (laurent k p).commutes a

theorem laurent_chart (i : Side.{u}) (f : k[X]) :
    laurent k p (chartRing k i f) = chartRing k i (expand k p f) := by
  suffices (laurent k p).comp (chartRing k i) = (chartRing k i).comp (expand k p) from
    DFunLike.congr_fun this f
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply, AlgHom.comp_apply, expand_X, map_pow]
  cases i with
  | zero =>
    change laurent k p (toLaurent X) = (toLaurent X) ^ p
    rw [toLaurent_X, laurent_T, LaurentPolynomial.T_pow]
  | infinity =>
    change laurent k p (invert (toLaurent X)) = (invert (toLaurent X)) ^ p
    rw [toLaurent_X, LaurentPolynomial.invert_T, laurent_T, LaurentPolynomial.T_pow]

def chart : A₀ ⟶ A₀ := Spec.map (CommRingCat.ofHom (expand k p).toRingHom)

private def ringMap : Γ(A₀, U₀) ⟶ Γ(A₀, U₀) :=
  CommRingCat.ofHom ((Overlap.scalars k).symm.toRingHom.comp
    ((laurent k p).toRingHom.comp (Overlap.scalars k).toRingHom))

def overlap : W₀ ⟶ W₀ :=
  let e := (IsAffineOpen.Spec_basicOpen (R := .of k[X]) (X : k[X])).isoSpec
  e.hom ≫ Spec.map (ringMap k p) ≫ e.inv

private theorem conjugate {Y : Scheme.{u}} {U : Y.Opens} (h : IsAffineOpen U)
    (f : Γ(Y, U) ⟶ Γ(Y, U)) :
    (h.isoSpec.hom ≫ Spec.map f ≫ h.isoSpec.inv).appTop ≫ U.topIso.hom = U.topIso.hom ≫ f := by
  rw [Scheme.comp_appTop, Scheme.comp_appTop, h.isoSpec_hom_appTop, h.isoSpec_inv_appTop]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

theorem overlap_coeff (s : Γ(W₀, ⊤)) :
    Twist.coeff k ((overlap k p).appTop s) = laurent k p (Twist.coeff k s) := by
  have h := conjugate (IsAffineOpen.Spec_basicOpen (R := .of k[X]) (X : k[X])) (ringMap k p)
  change Overlap.scalars k (((overlap k p).appTop ≫ (U₀).topIso.hom) s) = _
  unfold overlap
  rw [h]
  exact (Overlap.scalars k).apply_symm_apply _

theorem overlap_power (n : ℤ) :
    (overlap k p).appTop (power k n) = power k (p * n) := by
  apply (Twist.coeff k).injective
  rw [overlap_coeff, power, power, RingEquiv.apply_symm_apply, laurent_T,
    RingEquiv.apply_symm_apply]

/-- Pull back an arbitrary numerator through the actual overlap transition. -/
theorem overlap_entry (n : ℤ) (f : k[X]) :
    Twist.coeff k ((overlap k p).appTop ((Twist.coeff k).symm (LogClass.entry k n f))) =
      LogClass.entry k (p * n) (expand k p f) := by
  rw [overlap_coeff, RingEquiv.apply_symm_apply, LogClass.entry_eq, map_mul, laurent_T,
    laurent_chart, LogClass.entry_eq]

theorem overlap_projection (i : Side.{u}) :
    overlap k p ≫ projection k i = projection k i ≫ chart k p := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of k[X])).inv, Scheme.comp_appTop, Scheme.comp_appTop,
    chart, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  apply ConcreteCategory.hom_ext
  intro f
  apply (Twist.coeff k).injective
  change Twist.coeff k ((overlap k p).appTop ((projection k i).appTop
    ((Scheme.ΓSpecIso (.of k[X])).inv f))) =
      Twist.coeff k ((projection k i).appTop ((Scheme.ΓSpecIso (.of k[X])).inv (expand k p f)))
  rw [overlap_coeff, projection_coordinate, projection_coordinate, laurent_chart]

private theorem agree :
    pullback.fst (chartMap k Side.zero) (chartMap k Side.infinity) ≫ chart k p ≫
        chartMap k Side.zero =
      pullback.snd _ _ ≫ chart k p ≫ chartMap k Side.infinity := by
  rw [← cancel_epi (overlapIso k).hom, ← Category.assoc _ (pullback.fst _ _),
    ← Category.assoc _ (pullback.snd _ _)]
  change projection k Side.zero ≫ chart k p ≫ chartMap k Side.zero =
    projection k Side.infinity ≫ chart k p ≫ chartMap k Side.infinity
  rw [← Category.assoc, ← Category.assoc, ← overlap_projection, ← overlap_projection,
    Category.assoc, Category.assoc, (intersection k).w]

private theorem compatible (i j : Side.{u}) :
    pullback.fst (chartMap k i) (chartMap k j) ≫ chart k p ≫ chartMap k i =
      pullback.snd _ _ ≫ chart k p ≫ chartMap k j := by
  by_cases h : i = j
  · subst j
    rw [show pullback.fst (chartMap k i) (chartMap k i) = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]
  cases i <;> cases j
  · exact (h rfl).elim
  · exact agree k p
  · rw [← cancel_epi (pullbackSymmetry (chartMap k Side.zero) (chartMap k Side.infinity)).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact (agree k p).symm
  · exact (h rfl).elim

/-- Endomorphism of the actual glued scheme. -/
def powerMap : model k ⟶ model k :=
  (cover k).glueMorphisms (fun i => chart k p ≫ chartMap k i) (compatible k p)

theorem chart_powerMap (i : Side.{u}) :
    chartMap k i ≫ powerMap k p = chart k p ≫ chartMap k i :=
  (cover k).ι_glueMorphisms (fun i => chart k p ≫ chartMap k i) (compatible k p) i

theorem over_base : powerMap k p ≫ base k = base k := by
  apply (cover k).hom_ext
  intro i
  rw [cover_map, ← Category.assoc, chart_powerMap, Category.assoc, chartMap_base]
  unfold chart chartBase
  rw [← Spec.map_comp]
  congr 1
  apply ConcreteCategory.hom_ext
  intro a
  exact expand_C p a

end
end GLC1.ProjectiveLine.Power
