import GLCProjectiveInferReduction
import GLCProjectiveInferHorizontal
import GLCProjectiveInferConnection
import GLCProjectiveInferFrames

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

open KUniversal Cohomology
variable {S F : (space k).Modules} (d : underlying S ⟶ underlying F)
variable (x : Line k .geometric false)

theorem chart_equation (a : S ≅ sectionsLine x) (c : F ≅ sectionsForms x)
    (h : d ≫ forgetMap c.hom = forgetMap a.hom ≫ nabla x)
    (i : Side.{u}) (U : (space k).Opens) (s : Sec S U) :
    (frameLeg (frames (w := formUnit x) c) i).val.app (op U) (d.val.app (op U) s) =
    (pieces x i).app U ((frameLeg (frames (w := lineUnit x) a) i).val.app (op U) s) := by
  have hs := congrArg (fun f : underlying S ⟶ underlying (sectionsForms x) =>
    f.val.app (op U) s) h
  rw [legs, legs]
  refine (congrArg ((proj k (formUnit x) i).val.app (op U)) hs).trans ?_
  exact operation_chart _ _ (pieces x) (middle x) (Effective.horizontal x) U _ i

theorem reduced_derivative (i : Side.{u}) (s : DualNumber k[X]) :
    (connection (RegularDR.chartDer k i) (coeff x i) s).fst =
      RegularDR.chartDer k i s.fst := by
  change RegularDR.chartDer k i s.fst + side i (0 : k[X] × k[X]) * s.fst = _
  rw [map_zero, zero_mul, add_zero]

variable (L : AFrame.LocallyLine S)
    (τ : (pull (AFrame.inclusion k)).obj S ≅ 𝒪 (model k))
local notation "q" => inferredFrames (AFrame.charts L τ)
local notation "v" => extractedTransition q

/-- Only a locally free line, one trivialization on the actual special fibre
and an intrinsic relative connection. The signed operators in the lifted
frames and their horizontal transition follow. -/
theorem reconstruct (hd : KLine.Connection (differential k) d) :
    (v).val.fst = 1 ∧
    ∃ y : Line k .geometric false, transition k y.data = v ∧
      Intertwines (Cup.deriv k) (leftForm k (forms k y.data)) (rightForm k (forms k y.data)) v ∧
      ∃ (a : S ≅ sectionsLine y) (c : F ≅ sectionsForms y),
        frames (w := lineUnit y) a = q ∧
        (∀ (i : Side.{u}) (U : (space k).Opens) (s : Sec S U),
          (frameLeg (frames (w := formUnit y) c) i).val.app (op U) (d.val.app (op U) s) =
            ((localOp (relative (RegularDR.chartDer k i)) (coeff y i)).direct (chart k i)).app U
              ((frameLeg q i).val.app (op U) s)) ∧
        d ≫ forgetMap c.hom = forgetMap a.hom ≫ nabla y ∧
        d ≫ forgetMap (c ≪≫ DualForms.comparison y).hom =
          forgetMap a.hom ≫ DualForms.connectionK y := by
  have hn := normalized L τ
  let y := fromUnit v
  have ht : transition k y.data = v := transition_fromUnit v hn
  have E : lineUnit y = normalizedWeights v := by
    funext i
    cases i
    · exact ht
    · rfl
  have h : framedCommon q (lineUnit y) Side.zero = framedCommon q (lineUnit y) Side.infinity := by
    rw [E]
    exact extracted_agrees q
  let a : S ≅ sectionsLine y := compareFramesIso q h
  have ha : frames (w := lineUnit y) a = q :=
    funext fun i => Iso.ext (compareFrames_restrict q h i)
  obtain ⟨c,hc⟩ := automatic d hd y a
  refine ⟨hn,y,ht,?_,a,c,ha,?_,hc,KLine.compare y a c d hc⟩
  · rw [← ht]
    exact (compatible_iff k y.data).mpr (closed y)
  · intro i U s
    have e := chart_equation d y a c hc i U s
    rw [ha] at e
    exact e

end
end GLC1.ProjectiveLine.Infer
