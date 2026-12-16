import GLCProjectiveLineForms
import GLCProjectiveLineCharts

/-!
# Gluing the two chart modules of Kähler differentials

On each affine chart take the tilde of its relative differential module.
On the intersection identify the two pullbacks in the Laurent dX frame.
The signed chart frames intertwine this datum with the actual twist −2.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial KaehlerDifferential
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCSchemeModuleScalar
set_option warningAsError true
set_option maxHeartbeats 450000

namespace GLC1.ProjectiveLine.Forms
noncomputable section
universe u
open TwoChart Twist
variable (k : Type u) [Field k]
local notation "A₀" => Spec (CommRingCat.of k[X])
local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)
local notation "O₀" => SheafOfModules.unit (Scheme.ringCatSheaf W₀)
local notation "M₀" => ModuleCat.of k[X] (Ω[k[X]⁄k])

abbrev chartForms : (A₀).Modules := ModuleCat.tilde M₀

def chartFrame (i : Side.{u}) : chartForms k ≅ chartLine k :=
  GLCAffineTildeFunctor.sheafIso (M := M₀) (N := ModuleCat.of k[X] k[X]) (frame k i)

abbrev onOpen (i : Side.{u}) : (W₀).Modules :=
  (pull (projection k i)).obj (chartForms k)

def restrictedFrame (i : Side.{u}) : onOpen k i ≅ restricted k i :=
  (pull (projection k i)).mapIso (chartFrame k i)

/-- The algebra maps used for Kähler pullback are the two scheme projections
in the chosen Laurent coordinates. -/
theorem projection_coordinate (i : Side.{u}) (p : k[X]) :
    Twist.coeff k ((projection k i).appTop ((Scheme.ΓSpecIso (.of k[X])).inv p)) = chartRing k i p := by
  cases i
  · exact first_polynomial k p
  · exact second_polynomial k p

/-- Restrict a chart differential by the unit of pullback and pushforward. -/
def restrictForm (i : Side.{u}) (ω : Ω[k[X]⁄k]) : (onOpen k i).val.obj (op ⊤) :=
  ((schemeAdj (projection k i)).unit.app (chartForms k)).val.app (op ⊤)
    (ModuleCat.Tilde.const M₀ ω 1 ⊤ (fun _ _ => Submonoid.one_mem _))

theorem restrictedFrame_apply (i : Side.{u}) (ω : Ω[k[X]⁄k]) :
    (restrictedFrame k i).hom.val.app (op ⊤) (restrictForm k i ω) =
      numerator (projection k i) (frame k i ω) := by
  let t := ModuleCat.Tilde.const M₀ ω 1 ⊤ (fun _ _ => Submonoid.one_mem _)
  have h := (schemeAdj (projection k i)).unit.naturality (chartFrame k i).hom
  refine (congrArg (fun g : chartForms k ⟶ (push (projection k i)).obj (restricted k i) =>
    g.val.app (op ⊤) t) h.symm).trans ?_
  change ((schemeAdj (projection k i)).unit.app (chartLine k)).val.app (op ⊤)
    ((chartFrame k i).hom.val.app (op ⊤) t) = _
  dsimp only [chartFrame, t]
  rw [GLCAffineTildeFunctor.sheafIso_const]
  rfl

private theorem scalar_one : scalar (1 : Γ(W₀, ⊤)) = 𝟙 O₀ := by
  apply ((O₀).unitHomEquiv.trans (sectionsTop _)).injective
  exact scalar_atOne _

/-- The signed generator of each chart, pulled to the Laurent overlap. -/
def jacobianScale (i : Side.{u}) : O₀ ≅ O₀ := by
  let a := (Twist.coeff k).symm (jacobian k i)
  haveI : IsIso (scalar a) := by
    dsimp only [a]
    cases i with
    | zero =>
      rw [jacobian_zero, map_one, scalar_one]
      infer_instance
    | infinity =>
      rw [jacobian_infinity]
      exact (scale k (-2)).isIso_hom
  exact asIso (scalar a)

def overlapFrame (i : Side.{u}) : onOpen k i ≅ O₀ :=
  restrictedFrame k i ≪≫ trivial (projection k i) ≪≫ jacobianScale k i

/-- Read any section in the actual Laurent differential module. -/
def read (i : Side.{u}) (s : (onOpen k i).val.obj (op ⊤)) : Ω[LaurentPolynomial k⁄k] :=
  (laurentFrame k).symm (Twist.coeff k ((overlapFrame k i).hom.val.app (op ⊤) s))

private theorem scalar_top (a s : Γ(W₀, ⊤)) :
    (scalar a).val.app (op (⊤ : (W₀).Opens)) s = s * a := by
  rw [scalar_app]
  change s * (W₀).presheaf.map (𝟙 _) a = s * a
  rw [(W₀).presheaf.map_id]
  rfl

/-- On every chart numerator the sheaf restriction computes Kähler pullback. -/
theorem read_restrictForm (i : Side.{u}) (ω : Ω[k[X]⁄k]) :
    read k i (restrictForm k i ω) = pullForm k (chartRing k i) ω := by
  apply (laurentFrame k).injective
  rw [read, LinearEquiv.apply_symm_apply, pullForm_coordinate]
  change Twist.coeff k ((scalar ((Twist.coeff k).symm (jacobian k i))).val.app (op (⊤ : (W₀).Opens))
    ((trivial (projection k i)).hom.val.app (op ⊤)
      ((restrictedFrame k i).hom.val.app (op ⊤) (restrictForm k i ω)))) = _
  rw [scalar_top, restrictedFrame_apply, trivial_numerator, map_mul, projection_coordinate,
    RingEquiv.apply_symm_apply]

/-- The differential gluing is formed from the two identifications with
the Laurent dX frame, using the Jacobians above. -/
def datum : Twist.Datum k where
  obj _ := chartForms k
  change i j := overlapFrame k i ≪≫ (overlapFrame k j).symm
  identity i := (overlapFrame k i).hom_inv_id
  cocycle i j l := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

private theorem apply_comp {S : Scheme.{u}} {M N P : S.Modules} (f : M ⟶ N)
    (g : N ⟶ P) (a : M ⟶ P) (h : f ≫ g = a) (s : M.val.obj (op ⊤)) :
    g.val.app (op ⊤) (f.val.app (op ⊤) s) = a.val.app (op ⊤) s := by
  subst a
  rfl

theorem read_change (i j : Side.{u}) (s : (onOpen k i).val.obj (op ⊤)) :
    read k j (((datum k).change i j).hom.val.app (op ⊤) s) = read k i s := by
  have h : ((datum k).change i j).hom ≫ (overlapFrame k j).hom = (overlapFrame k i).hom := by
    change ((overlapFrame k i).hom ≫ (overlapFrame k j).inv) ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold read
  apply congrArg (laurentFrame k).symm
  apply congrArg (Twist.coeff k)
  exact apply_comp (S := W₀) (M := onOpen k i) (N := onOpen k j) (P := O₀)
    ((datum k).change i j).hom (overlapFrame k j).hom (overlapFrame k i).hom h s

private def targetFrame : (i : Side.{u}) → restricted k i ≅ O₀
  | Side.zero => trivial (projection k Side.zero)
  | Side.infinity => trivial (projection k Side.infinity) ≪≫ scale k (-2)

private theorem frame_comparison (i : Side.{u}) :
    (overlapFrame k i).hom = (restrictedFrame k i).hom ≫ (targetFrame k i).hom := by
  change (restrictedFrame k i).hom ≫ (trivial (projection k i)).hom ≫
    scalar ((Twist.coeff k).symm (jacobian k i)) = _
  cases i with
  | zero => rw [jacobian_zero, map_one, scalar_one, Category.comp_id]; rfl
  | infinity => rw [jacobian_infinity]; rfl

/-- The chart isomorphisms give an isomorphism of the two gluing data
on every ordered pair of charts. -/
theorem change_comparison (i j : Side.{u}) :
    ((datum k).change i j).hom ≫ (restrictedFrame k j).hom =
      (restrictedFrame k i).hom ≫ ((twist k (-2)).change i j).hom := by
  have ht : ((twist k (-2)).change i j).hom =
      (targetFrame k i).hom ≫ (targetFrame k j).inv := by cases i <;> cases j <;> rfl
  rw [ht, ← cancel_mono (targetFrame k j).hom, Category.assoc, ← frame_comparison,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← frame_comparison]
  change ((overlapFrame k i).hom ≫ (overlapFrame k j).inv) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

open Equalizer
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

/-- Identify the two restrictions of the glued twist with the chart differential modules. -/
def zeroChart : (pull j₀).obj (sheaf k (-2)) ≅ chartForms k :=
  Charts.zeroIso k (-2) ≪≫ (chartFrame k Side.zero).symm

def infinityChart : (pull j₁).obj (sheaf k (-2)) ≅ chartForms k :=
  Charts.infinityIso k (-2) ≪≫ (chartFrame k Side.infinity).symm

/-- The actual twist sheaf realizes the differential gluing on this cover. -/
theorem realized_change :
    ((datum k).change Side.infinity Side.zero).hom ≫ (restrictedFrame k Side.zero).hom =
      (restrictedFrame k Side.infinity).hom ≫
        (Charts.infinityOverlap k (-2)).inv ≫ (Charts.zeroOverlap k (-2)).hom := by
  rw [Charts.transition]
  exact change_comparison k Side.infinity Side.zero

end
end GLC1.ProjectiveLine.Forms
