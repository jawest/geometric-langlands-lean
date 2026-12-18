import GLCProjectiveKLineRealize

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

variable {S : (space k).Modules} {w : Weights k} (a : S ≅ glued k w)

def frames (i : Side.{u}) : (pull (chart k i)).obj S ≅ dualChartLine k :=
  (pull (chart k i)).mapIso a ≪≫ chartIso k w i

theorem legs (i : Side.{u}) :
    frameLeg (frames a) i = a.hom ≫ proj k w i := by
  change (schemeAdj (chart k i)).homEquiv _ _
    ((pull (chart k i)).map a.hom ≫ (chartIso k w i).hom) = _
  rw [Adjunction.homEquiv_naturality_left]
  refine congrArg (fun f => a.hom ≫ f) ?_
  exact ((schemeAdj (chart k i)).homEquiv _ _).apply_symm_apply _

theorem agree :
    framedCommon (frames a) w Side.zero = framedCommon (frames a) w Side.infinity := by
  apply Iso.ext
  apply ((schemeAdj (common k)).homEquiv _ _).injective
  have hh (i : Side.{u}) :
      (schemeAdj (common k)).homEquiv _ _ (framedCommon (frames a) w i).hom =
        frameLeg (frames a) i ≫ Effective.boundary k w i :=
    ReverseDescent.common_transpose (chart k) (opening k) (common k) (route k)
      (toCommon k w) (frames a) i
  rw [hh, hh, legs, legs, Category.assoc, Category.assoc]
  exact congrArg (fun f => a.hom ≫ f) (pb (Effective.boundary k w)).w

theorem transition_of_iso {b : Bool} (x : Line k .geometric b) (e : S ≅ sectionsLine x) :
    extractedTransition (frames (w := lineUnit x) e) = transition k x.data := by
  apply extracted_eq
  rw [show normalizedWeights (transition k x.data) = lineUnit x from
    funext fun i => by cases i <;> rfl]
  exact agree _

open DeRham
def fromUnit (v : (DualNumber (LaurentPolynomial k))ˣ) : Line k .geometric false :=
  ⟨dZero k (Rigid.liftFunction k ((Cech.overlapCoordinate k).symm v.val.snd)),
    (compatible_iff k _).mpr (dOne_dZero k _)⟩

theorem transition_fromUnit (v : (DualNumber (LaurentPolynomial k))ˣ) (h : v.val.fst = 1) :
    transition k (fromUnit v).data = v := by
  change step (Cech.overlapCoordinate k (Cech.sectionDifference k 0
    (Rigid.liftFunction k ((Cech.overlapCoordinate k).symm v.val.snd)))) = v
  rw [Rigid.lift_function, LinearEquiv.apply_symm_apply, step_all v h]

end
end GLC1.ProjectiveLine.Infer
