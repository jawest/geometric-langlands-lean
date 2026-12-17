import GLCProjectiveCartierFreeSheaf
import GLCProjectiveCartierFreeFinite

/-! The two restriction routes agree on the actual direct image.
For functions the infinity coordinate is Y = X⁻¹. The minus in −dY
belongs to the form frame and does not multiply the functions. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerCover
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "P" => AlgHom.toRingHom (expand k p)
local notation "Q" => AlgHom.toRingHom (stretch k p)
local notation "𝒪₁" B => SheafOfModules.unit (Scheme.ringCatSheaf B)

private theorem edge_comp {S B D : Scheme.{u}} {i : B ⟶ D} {j : S ⟶ B} {l : S ⟶ D}
    {a : B ⟶ B} {b : S ⟶ S} {F : D ⟶ D}
    (w : j ≫ i = l) (e : i ≫ F = a ≫ i) (q : j ≫ a = b ≫ j)
    (r : l ≫ F = b ≫ l) :
    edge e ≫ bring i j l w (edge q) = edge r := by
  have t : toPushUnit i ≫ bring i j l w (toPushUnit j) = toPushUnit l := by
    subst l
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    rintro ⟨U⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (toPushUnit j).val.app (op (i ⁻¹ᵁ U)) ((toPushUnit i).val.app (op U) x) =
      (toPushUnit (j ≫ i)).val.app (op U) x
    rw [toPushUnit_app i, toPushUnit_app j, toPushUnit_app (j ≫ i)]
    rfl
  have h := Global.paste w e q r (Iso.refl ((push a).obj (𝒪₁ B)))
    (Iso.refl ((push b).obj (𝒪₁ S))) (toPushUnit j) (edge q)
    (by rw [Iso.refl_hom, Category.id_comp, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]; rfl)
  simp only [Global.via, Iso.trans_hom, Iso.refl_hom, Functor.mapIso_hom,
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  unfold edge at *
  rw [Category.assoc, ← h, ← Category.assoc, ← CategoryTheory.Functor.map_comp, t]

local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "a₀" => Spec.map (CommRingCat.ofHom P)
local notation "b₀" => Spec.map (CommRingCat.ofHom Q)
local notation "l₀" => (j Side.zero) ≫ ι Side.zero

omit [NeZero p] in
theorem overlap_route (i : Side.{u}) :
    edge (Global.chart_power k p i) ≫ bring (ι i) (j i) (l₀) (Global.common_chart k i)
      (edge (Global.chart_stretch k p i)) = edge (Global.common_power k p) :=
  edge_comp _ _ _ _

omit [NeZero p] in
theorem edge_num (i : Side.{u}) (f : k[X]) :
    (edge (Global.chart_stretch k p i)).val.app (op ⊤) (StructureSheaf.toOpen k[X] ⊤ f) =
      StructureSheaf.toOpen L₀ ⊤ (Forms.chartRing k i f) :=
  (edge_top (Global.chart_stretch k p i) (StructureSheaf.toOpen k[X] ⊤ f)).trans
    (pull_const (Forms.chartRing k i).toRingHom ⊤ f)

omit [NeZero p] in
theorem function_edge (i : Side.{u}) :
    edge (Global.chart_stretch k p i) = (upstairs k p 1).restrict i := by
  apply Frame.ext (U := (upstairs k p 1).chart)
  intro m
  have h := restriction_num k p 1 i m
  rw [mul_one] at h
  have e : (upstairs k p 1).chart.sectionOf m = StructureSheaf.toOpen k[X] ⊤ m :=
    directIso_num P ⊤ m
  rw [e]
  exact (edge_num k p i m).trans h.symm

/-- On positive indices the permutation of residues is i ↦ p-i. -/
def oppositeIndex (i : Fin p) (h : 0 < i.val) : Fin p := ⟨p - i.val, by omega⟩

theorem zero_basis (i : Fin p) :
    (edge (Global.chart_stretch k p Side.zero)).val.app (op ⊤)
      (StructureSheaf.toOpen k[X] ⊤ (chartBasis k p i)) =
        StructureSheaf.toOpen L₀ ⊤ (laurentBasis k p i) := by
  rw [chartBasis_apply, laurentBasis_apply, edge_num]
  exact congrArg (StructureSheaf.toOpen L₀ ⊤) (toLaurent_X_pow i.val)

theorem infinity_unit :
    (edge (Global.chart_stretch k p Side.infinity)).val.app (op ⊤)
      (StructureSheaf.toOpen k[X] ⊤ (chartBasis k p 0)) =
        StructureSheaf.toOpen L₀ ⊤ (laurentBasis k p 0) := by
  rw [chartBasis_apply, laurentBasis_apply, edge_num]
  change StructureSheaf.toOpen L₀ ⊤ (Forms.chartRing k Side.infinity (X ^ (0 : ℕ))) =
    StructureSheaf.toOpen L₀ ⊤ (T (0 : ℤ))
  rw [pow_zero, map_one, LaurentPolynomial.T_zero]

/-- The scalar T(-1) is downstairs, so it acts upstairs by T(-p). -/
theorem infinity_basis (i : Fin p) (h : 0 < i.val) :
    (edge (Global.chart_stretch k p Side.infinity)).val.app (op ⊤)
      (StructureSheaf.toOpen k[X] ⊤ (chartBasis k p i)) =
        StructureSheaf.toOpen L₀ ⊤
          ((T (-1) : L₀) • laurentBasis k p (oppositeIndex p i h)) := by
  rw [chartBasis_apply, laurentBasis_apply, edge_num]
  apply congrArg (StructureSheaf.toOpen L₀ ⊤)
  change LaurentPolynomial.invert (toLaurent (X ^ i.val : k[X])) =
    stretch k p (T (-1)) * T ((p - i.val : ℕ) : ℤ)
  rw [toLaurent_X_pow, LaurentPolynomial.invert_T, stretch_T, ← LaurentPolynomial.T_add,
    mul_neg_one]
  congr 1
  omega

end
end GLC1.ProjectiveLine.Cartier.PowerCover
