import GLCProjectiveAugmentPushed

/-! Transport the overlap coordinate X through the inverse section comparison. Its actual boundary reads −dX. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

theorem conjugate {K : CochainComplex AddCommGrp.{u} ℤ} {T : ShortComplex AddCommGrp.{u}}
    (e : K ≅ window T) (x : T.X₂) :
    e.hom.f 2 (K.d 1 2 (e.inv.f 1 x)) = T.g x := by
  have a : e.inv.f 2 ≫ e.hom.f 2 = 𝟙 _ := HomologicalComplex.congr_hom e.inv_hom_id 2
  have h : e.inv.f 1 ≫ K.d 1 2 ≫ e.hom.f 2 = T.g := by
    rw [← Category.assoc, e.inv.comm, Category.assoc, a, Category.comp_id]
    exact CochainComplex.of_d _ _ _ 1
  exact CategoryTheory.congr_fun h x

open AlgebraicGeometry TwoChart GLCSchemeModulePullback
open scoped Pushed
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity

variable (p : ℕ) [NeZero p] [CharP k p]

def sectionComplex := ((sections (Z).carrier).mapHomologicalComplex
  (ComplexShape.up ℤ)).obj (resolved k p)

def transportLast : DeRham.Middle k → Cech.Intersection k :=
  fun x => (deRhamIso k p).hom.f 2 ((sectionComplex k p).d 1 2 ((deRhamIso k p).inv.f 1 x))

theorem transportLast_eq (x : DeRham.Middle k) :
    transportLast k p x = DeRham.dOne k x :=
  conjugate (T := (DeRham.total k).map (forgetK k)) (deRhamIso k p) x

theorem negative_dX :
    Cech.overlapCoordinate k
      (transportLast k p ((Cech.overlapCoordinate k).symm (LaurentPolynomial.T 1), 0)) = -1 := by
  rw [transportLast_eq, DeRham.dOne_apply]
  simp only [map_zero, zero_sub, map_neg, DeRham.overlapD_apply,
    LinearEquiv.apply_symm_apply, Forms.laurentFrame_dX]

end
end GLC1.ProjectiveLine.Cartier.Augmentation
