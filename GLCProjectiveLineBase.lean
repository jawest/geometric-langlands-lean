import GLCProjectiveLineSections

/-!
# Base-linear sections of the two-chart twist

Glue the structure morphisms to Spec k. Their pullback on functions
gives the scalar action on sections of the actual equalizer sheaf.
For the convention p(X) = X^z q(X⁻¹), restriction to the zero chart
identifies sections with polynomials of degree at most n when z = n ≥ 0.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.Sections
noncomputable section
universe u
open TwoChart Equalizer

variable (k : Type u) [Field k]
local notation "A₀" => Spec (CommRingCat.of k[X])
local notation "K₀" => Spec (CommRingCat.of k)

def chartBase : A₀ ⟶ K₀ := Spec.map (CommRingCat.ofHom (C : k →+* k[X]))

private theorem agree :
    pullback.fst (chartMap k Side.zero) (chartMap k Side.infinity) ≫ chartBase k =
      pullback.snd _ _ ≫ chartBase k := by
  rw [← cancel_epi (overlapIso k).hom, ← Category.assoc, ← Category.assoc]
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of k)).inv,
    ← cancel_mono (Overlap.punctured k).topIso.hom]
  simp only [Scheme.comp_appTop _ (chartBase k)]
  simp only [chartBase, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  apply ConcreteCategory.hom_ext
  intro a
  apply (Overlap.scalars k).injective
  change coordinates k ((overlapIso k).hom ≫ pullback.fst _ _) (C a) =
    coordinates k ((overlapIso k).hom ≫ pullback.snd _ _) (C a)
  rw [first_polynomial, second_polynomial, toLaurent_C, LaurentPolynomial.invert_C]

private theorem compatibleBase (i j : Side.{u}) :
    pullback.fst (chartMap k i) (chartMap k j) ≫ chartBase k =
      pullback.snd _ _ ≫ chartBase k := by
  by_cases h : i = j
  · subst j
    rw [show pullback.fst (chartMap k i) (chartMap k i) = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]
  cases i <;> cases j
  · exact (h rfl).elim
  · exact agree k
  · rw [← cancel_epi (pullbackSymmetry (chartMap k Side.zero) (chartMap k Side.infinity)).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact (agree k).symm
  · exact (h rfl).elim

/-- The structure morphism of the glued scheme over the field. -/
def base : model k ⟶ K₀ :=
  (cover k).glueMorphisms (fun _ => chartBase k) (compatibleBase k)

theorem chartMap_base (i : Side.{u}) : chartMap k i ≫ base k = chartBase k :=
  (cover k).ι_glueMorphisms (fun _ => chartBase k) (compatibleBase k) i

def baseScalars : k →+* Γ(model k, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop).hom

theorem chartScalar_base (i : Side.{u}) (a : k) :
    chartScalar k i (baseScalars k a) = C a := by
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop ≫ (chartMap k i).appTop ≫
    (Scheme.ΓSpecIso (.of k[X])).hom) a = _
  rw [← Category.assoc (base k).appTop, ← Scheme.comp_appTop, chartMap_base, chartBase,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

/-- Sections over the top open of the glued scheme. -/
abbrev Global (z : ℤ) := (sheaf k z).val.obj (op ⊤)

/-- Restriction of scalars along the structure morphism, scoped to this namespace. -/
scoped instance globalModule (z : ℤ) : Module k (Global k z) :=
  Module.compHom (Global k z) (baseScalars k)

theorem global_smul (z : ℤ) (a : k) (x : Global k z) :
    a • x = baseScalars k a • x := rfl

/-- The Laurent matching comparison over k, using the action on the sheaf. -/
def globalLinearEquiv (z : ℤ) : Global k z ≃ₗ[k] matching k z where
  __ := globalEquiv k z
  map_smul' a x := by
    apply Subtype.ext
    change (globalEquiv k z (a • x)).val =
      (a • (globalEquiv k z x).val.1, a • (globalEquiv k z x).val.2)
    rw [global_smul, globalEquiv_smul, chartScalar_base, chartScalar_base,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]

/-- A nonnegative twist is read in the zero chart. -/
def globalDegreeEquiv (n : ℕ) : Global k (n : ℤ) ≃ₗ[k] degreeLE k n :=
  (globalLinearEquiv k n).trans (matchingEquiv k n)

theorem globalDegreeEquiv_apply (n : ℕ) (x : Global k (n : ℤ)) :
    (globalDegreeEquiv k n x).val =
      coordinate k Side.zero ((left k n).val.app (op ⊤) x) := rfl

theorem global_finrank (n : ℕ) : Module.finrank k (Global k (n : ℤ)) = n + 1 :=
  (globalLinearEquiv k n).finrank_eq.trans (matching_finrank k n)

/-- There are no nonzero sections at negative twist. -/
theorem global_negative {z : ℤ} (hz : z < 0) (x : Global k z) : x = 0 := by
  apply (globalEquiv k z).injective
  rw [map_zero]
  apply Subtype.ext
  exact (matching_negative k hz).le (globalEquiv k z x).property

/-- The inverse glues the given polynomial to its padded reversal at infinity. -/
theorem globalDegreeEquiv_symm (n : ℕ) (p : degreeLE k n) :
    (left k n).val.app (op ⊤) ((globalDegreeEquiv k n).symm p) =
      polynomial k Side.zero p.val ∧
    (right k n).val.app (op ⊤) ((globalDegreeEquiv k n).symm p) =
      polynomial k Side.infinity (p.val.reverse * X ^ (n - p.val.natDegree)) :=
  globalEquiv_symm k n ((matchingEquiv k n).symm p)

end
end GLC1.ProjectiveLine.Sections
