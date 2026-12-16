import GLCProjectiveLineCechSections
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The short exact two-chart Čech resolution

The equalizer inclusion is the kernel of the difference of the two
restriction maps. On opens inside either chart the opposite restriction
is an isomorphism on sections. Thus every germ of an overlap section
lifts locally. Global surjectivity is neither needed nor assumed.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
set_option warningAsError true
set_option maxHeartbeats 700000

namespace GLC1.ProjectiveLine.Resolution
noncomputable section
universe u

section
variable {Y : Scheme.{u}} {P Q B : Y.Modules} (f : P ⟶ B) (g : Q ⟶ B)

private theorem surj_of_factor {M N L : Y.Modules} (a : M ⟶ N) (b : N ⟶ L)
    (c : M ⟶ L) (h : a ≫ b = c) (U : Y.Opens) (hc : Function.Surjective (c.val.app (op U))) :
    Function.Surjective (b.val.app (op U)) := by
  subst c
  intro y
  obtain ⟨x, hx⟩ := hc y
  exact ⟨a.val.app (op U) x, hx⟩

private theorem difference_surj (U : Y.Opens)
    (h : Function.Surjective (f.val.app (op U)) ∨ Function.Surjective (g.val.app (op U))) :
    Function.Surjective ((prod.fst ≫ f - prod.snd ≫ g).val.app (op U)) := by
  rcases h with hf | hg
  · refine surj_of_factor (prod.lift (𝟙 P) 0) _ f ?_ U hf
    rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, prod.lift_fst,
      prod.lift_snd, Category.id_comp, zero_comp, sub_zero]
  · refine surj_of_factor (prod.lift 0 (-𝟙 Q)) _ g ?_ U hg
    rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, prod.lift_fst,
      prod.lift_snd, zero_comp, Preadditive.neg_comp, Category.id_comp, zero_sub, neg_neg]

private theorem exact_equalizer {A D : Y.Modules} (a b : A ⟶ D) (h : Epi (a - b)) :
    (ShortComplex.mk (equalizer.ι a b) (a - b) (by
      rw [Preadditive.comp_sub, equalizer.condition, sub_self])).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (equalizer.ι a b))) h
  apply ShortComplex.exact_of_f_is_kernel
  exact Preadditive.isLimitKernelForkOfFork (limit.isLimit (parallelPair a b))

private theorem local_lifts {M N : Y.Modules} (a : M ⟶ N)
    (h : ∀ (U : Y.Opens) (x : Y), x ∈ U → ∃ V : Y.Opens, x ∈ V ∧ V ≤ U ∧
      Function.Surjective (a.val.app (op V))) :
    TopCat.Presheaf.IsLocallySurjective (X := Y.carrier)
      ((SheafOfModules.toSheaf Y.ringCatSheaf).map a).val := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  obtain ⟨V, hv, hu, hs⟩ := h U x hx
  exact ⟨V, homOfLE hu, hs (N.val.map (homOfLE hu).op t), hv⟩

end

open TwoChart Equalizer
variable (k : Type u) [Field k] (z : ℤ)
local notation "Y₀" => model k

/-- The two direct images form degree zero. -/
abbrev terms : (Y₀).Modules := chartPush k Side.zero ⨯ chartPush k Side.infinity

def augmentation : sheaf k z ⟶ terms k :=
  equalizer.ι (prod.fst ≫ fromZero k) (prod.snd ≫ fromInfinity k z)

/-- The second branch includes the prescribed twist transition. -/
def differential : terms k ⟶ overlapPush k :=
  prod.fst ≫ fromZero k - prod.snd ≫ fromInfinity k z

def resolution : ShortComplex (Y₀).Modules :=
  ShortComplex.mk (augmentation k z) (differential k z) (by
    unfold augmentation differential
    rw [Preadditive.comp_sub, equalizer.condition, sub_self])

/-- Evaluating on sections over the whole scheme recovers the difference
used in the first Čech quotient. -/
theorem differential_top (s : (terms k).val.obj (op ⊤)) :
    (differential k z).val.app (op ⊤) s =
      Cech.sectionDifference k z
        ((prod.fst : terms k ⟶ chartPush k Side.zero).val.app (op ⊤) s,
         (prod.snd : terms k ⟶ chartPush k Side.infinity).val.app (op ⊤) s) := rfl

/-- Taking the opposite chart as a lift makes the difference surjective on
every open contained in a chart. The infinity contribution has a minus sign. -/
theorem chart_surjective (i : Side.{u}) (U : (Y₀).Opens)
    (hu : U ≤ (chartMap k i).opensRange) :
    Function.Surjective ((differential k z).val.app (op U)) := by
  apply difference_surj (fromZero k) (fromInfinity k z) U
  cases i with
  | zero => exact Or.inr (Charts.fromInfinity_bijective_on_zero k z U hu).surjective
  | infinity => exact Or.inl (Charts.fromZero_bijective_on_infinity k U hu).surjective

/-- Restrict a representative to its intersection with a chart containing x. -/
theorem locally_surjective :
    TopCat.Presheaf.IsLocallySurjective (X := (Y₀).carrier)
      ((SheafOfModules.toSheaf (Y₀).ringCatSheaf).map (differential k z)).val := by
  apply local_lifts
  intro U x hx
  obtain ⟨i, y, hy⟩ := chartMap_cover k x
  refine ⟨U ⊓ (chartMap k i).opensRange, ⟨hx, ⟨y, hy⟩⟩, inf_le_left, ?_⟩
  exact chart_surjective k z i _ inf_le_right

/-- Surjectivity on every stalk of the underlying sheaves of abelian groups. -/
theorem stalk_surjective (x : model k) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrp.{u} x).map
      ((SheafOfModules.toSheaf (Y₀).ringCatSheaf).map (differential k z)).val) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    (locally_surjective k z) x

theorem differential_epi : Epi (differential k z) := by
  apply (SheafOfModules.toSheaf (Y₀).ringCatSheaf).epi_of_epi_map
  letI : Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf (Y₀).ringCatSheaf).map (differential k z)) :=
    locally_surjective k z
  exact Sheaf.epi_of_isLocallySurjective _

/-- The two direct images and the overlap give a short exact sequence
in the abelian category of modules on the glued scheme. -/
theorem shortExact : (resolution k z).ShortExact :=
  exact_equalizer (prod.fst ≫ fromZero k) (prod.snd ≫ fromInfinity k z) (differential_epi k z)

/-- For z < -1 the class of X⁻¹ obstructs lifting on the whole scheme. -/
theorem not_surjective_top (hz : z < -1) :
    ¬ Function.Surjective ((differential k z).val.app (op ⊤)) := by
  intro h
  obtain ⟨s, hs⟩ := h ((Cech.overlapCoordinate k).symm (LaurentPolynomial.T (-1)))
  rw [differential_top] at hs
  have e := congrArg (Cech.overlapCoordinate k) hs
  rw [Cech.compare_difference, LinearEquiv.apply_symm_apply] at e
  have hw := congrArg (Cech.window k z) e.symm
  rw [Cech.window_difference] at hw
  have h₁ := congrFun hw (⟨-1, hz, by decide⟩ : Set.Ioo z (0 : ℤ))
  change (LaurentPolynomial.T (-1) : LaurentPolynomial k) (-1) = 0 at h₁
  rw [LaurentPolynomial.T_apply, if_pos rfl] at h₁
  exact one_ne_zero h₁

end
end GLC1.ProjectiveLine.Resolution
