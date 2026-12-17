import GLCProjectiveCartierDirectResidue

/-! Glue the coefficient-preserving power maps on the same scheme as the
signed de Rham model. On the common Laurent chart the map is stretch. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Global
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Direct Polynomial
open GLCAffineCartier.Geometry
variable (k : Type u) [Field k] (p : ℕ)
local notation "L₀" => LaurentPolynomial k
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "a₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (expand k p)))
local notation "b₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (stretch k p)))

theorem laurentSquare : IsPullback (j Side.zero) (j Side.infinity)
    (ι Side.zero) (ι Side.infinity) := by
  let e := Scheme.Spec.mapIso (coordinatesIso k).toRingEquiv.toCommRingCatIso.op
  refine (intersection k).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [Iso.eq_inv_comp]
    change Spec.map (CommRingCat.ofHom (coordinatesIso k).toRingHom) ≫ zeroMap k = _
    unfold zeroMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (coordinates_poly k)))
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [Iso.eq_inv_comp]
    change Spec.map (CommRingCat.ofHom (coordinatesIso k).toRingHom) ≫ infinityMap k = _
    unfold infinityMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (coordinates_inverted k)))

theorem common_chart (i : Side.{u}) : (j i) ≫ (ι i) = l₀ := by
  cases i
  · rfl
  · exact (laurentSquare k).w.symm

theorem chart_stretch (i : Side.{u}) : (j i) ≫ a₀ = b₀ ≫ (j i) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (expand_chart k i p)))

private theorem agree :
    pullback.fst (ι Side.zero) (ι Side.infinity) ≫ a₀ ≫ (ι Side.zero) =
      pullback.snd _ _ ≫ a₀ ≫ (ι Side.infinity) := by
  rw [← cancel_epi (laurentSquare k).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
    ← Category.assoc, chart_stretch, ← Category.assoc (j Side.infinity), chart_stretch,
    Category.assoc, Category.assoc, (laurentSquare k).w]

private theorem compatible (i i' : Side.{u}) :
    pullback.fst (ι i) (ι i') ≫ a₀ ≫ (ι i) =
      pullback.snd _ _ ≫ a₀ ≫ (ι i') := by
  by_cases h : i = i'
  · subst i'
    rw [show pullback.fst (ι i) (ι i) = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]
  cases i <;> cases i'
  · exact (h rfl).elim
  · exact agree k p
  · rw [← cancel_epi (pullbackSymmetry (ι Side.zero) (ι Side.infinity)).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact (agree k p).symm
  · exact (h rfl).elim

def power : Z ⟶ Z :=
  (cover k).glueMorphisms (fun i => a₀ ≫ (ι i)) (compatible k p)

theorem chart_power (i : Side.{u}) : (ι i) ≫ power k p = a₀ ≫ (ι i) :=
  (cover k).ι_glueMorphisms (fun i => a₀ ≫ (ι i)) (compatible k p) i

theorem common_power : (l₀) ≫ power k p = b₀ ≫ (l₀) := by
  rw [Category.assoc, chart_power, ← Category.assoc, chart_stretch, Category.assoc]

end
end GLC1.ProjectiveLine.Cartier.Global
