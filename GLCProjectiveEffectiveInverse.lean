import GLCProjectiveEffectiveExtract
import GLCProjectiveEffectiveHorizontal
import Mathlib.Tactic.NormNum

/-! Reverse comparison at the level of the connection, not just the line.
The supplied local frames intertwine the local operators. On every global
open the horizontal square then follows from the two matching projections. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineTildeHomUnique GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
open Polynomial TwoChart InfLine Cartier.Direct Cohomology

variable {k : Type u} [Field k]
variable {b : Bool} (x : Line k .geometric b) {S T : (space k).Modules}
    (s : ∀ i : Side.{u}, (pull (chart k i)).obj S ≅ dualChartLine k)
    (t : ∀ i : Side.{u}, (pull (chart k i)).obj T ≅ dualChartLine k)
    (hs : framedCommon s (lineUnit x) Side.zero = framedCommon s (lineUnit x) Side.infinity)
    (ht : framedCommon t (formUnit x) Side.zero = framedCommon t (formUnit x) Side.infinity)

theorem compare_horizontal (d : underlying S ⟶ underlying T)
    (h : ∀ (i : Side.{u}) (U : (space k).Opens) (m : Sec S U),
      (frameLeg t i).val.app (op U) (d.val.app (op U) m) =
        (pieces x i).app U ((frameLeg s i).val.app (op U) m)) :
    d ≫ forgetMap (compareFramesIso t ht).hom =
      forgetMap (compareFramesIso s hs).hom ≫ nabla x := by
  apply (sheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  change (compareFrames t ht).val.app U (d.val.app U a) =
    operation _ _ (pieces x) (middle x) (horizontal x) U.unop ((compareFrames s hs).val.app U a)
  apply unique (boundary k (formUnit x)) U.unop
  intro i
  rw [operation_chart]
  have proj_app {Q : (space k).Modules} {w : Weights k}
      (q : ∀ j : Side.{u}, (pull (chart k j)).obj Q ≅ dualChartLine k)
      (hq : framedCommon q w Side.zero = framedCommon q w Side.infinity)
      (m : Sec Q U.unop) :
      (proj k w i).val.app U ((compareFrames q hq).val.app U m) =
        (frameLeg q i).val.app U m :=
    congrArg (fun f : Q ⟶ arm k i => f.val.app U m) (compareFrames_proj q hq i)
  exact (proj_app t ht _).trans ((h i U.unop a).trans
    (congrArg ((pieces x i).app U.unop) (proj_app s hs _).symm))

section Realize

variable {Q F : (space k).Modules}
  (q : ∀ i : Side.{u}, (pull (chart k i)).obj Q ≅ dualChartLine k)
  (f : ∀ i : Side.{u}, (pull (chart k i)).obj F ≅ dualChartLine k)

def signedWeights (a : (DualNumber (LaurentPolynomial k))ˣ) : Weights k
  | .zero => a
  | .infinity => jacUnit k

/-- A presentation theorem for an independently supplied module and its actual
additive connection on the thickened projective line. The two free frames,
their trivial reduction, and the signed overlap compatibility of the chart
operators are explicit hypotheses. The comparison is not an input. -/
theorem realize_presented (A : DualNumber (k[X] × k[X]))
    (hn : (extractedTransition q).val.fst = 1) (hA : A.fst = 0)
    (hI : Intertwines (Cup.deriv k) (leftForm k A) (rightForm k A) (extractedTransition q))
    (hf : framedCommon f (signedWeights (extractedTransition q)) Side.zero =
      framedCommon f (signedWeights (extractedTransition q)) Side.infinity)
    (d : underlying Q ⟶ underlying F)
    (hd : ∀ (i : Side.{u}) (U : (space k).Opens) (m : Sec Q U),
      (frameLeg f i).val.app (op U) (d.val.app (op U) m) =
        ((localOp (relative (RegularDR.chartDer k i)) (part i A)).direct (chart k i)).app U
          ((frameLeg q i).val.app (op U) m)) :
    ∃ x : Line k .geometric false,
      transition k x.data = extractedTransition q ∧ forms k x.data = A ∧
      ∃ (a : Q ≅ sectionsLine x) (c : F ≅ sectionsForms x),
        (∀ i, (pull (chart k i)).map a.hom ≫ (chartIso k (lineUnit x) i).hom = (q i).hom) ∧
        (∀ i, (pull (chart k i)).map c.hom ≫ (chartIso k (formUnit x) i).hom = (f i).hom) ∧
        d ≫ forgetMap c.hom = forgetMap a.hom ≫ nabla x := by
  obtain ⟨z, ⟨hz, hAz⟩, _⟩ := all_data k (extractedTransition q) A hn hA
  let x : Line k .geometric false := ⟨z, by
    change Intertwines (Cup.deriv k) (leftForm k (forms k z))
      (rightForm k (forms k z)) (transition k z)
    rw [hAz, hz]
    exact hI⟩
  have hL : lineUnit x = normalizedWeights (extractedTransition q) := by
    funext i
    cases i
    · exact hz
    · rfl
  have hF : formUnit x = signedWeights (extractedTransition q) := by
    funext i
    cases i
    · exact hz
    · rfl
  have hq : framedCommon q (lineUnit x) Side.zero =
      framedCommon q (lineUnit x) Side.infinity := by
    rw [hL]
    exact extracted_agrees q
  have hT : framedCommon f (formUnit x) Side.zero =
      framedCommon f (formUnit x) Side.infinity := by
    rw [hF]
    exact hf
  refine ⟨x, hz, hAz, compareFramesIso q hq, compareFramesIso f hT,
    compareFrames_restrict q hq, compareFrames_restrict f hT, ?_⟩
  apply compare_horizontal x q f hq hT d
  intro i U m
  unfold pieces chartOp coeff
  change _ = ((localOp (relative (RegularDR.chartDer k i)) (part i (forms k z))).direct (chart k i)).app U _
  rw [hAz]
  exact hd i U m

end Realize

/-- For the constructed connection one independently recovers its nonconstant
nilpotent transition from the underlying actual module sheaf and its frames. -/
theorem reread_transition :
    extractedTransition (chartIso k (lineUnit x)) = transition k x.data := by
  apply extracted_eq
  have e : normalizedWeights (transition k x.data) = lineUnit x :=
    funext fun i => by cases i <;> rfl
  rw [e]
  apply Iso.ext
  exact recovered_line x

open LaurentPolynomial (T) in
/-- The reverse comparison recovers a nonzero Laurent mode of the actual
mixed rational line, not just its trivial reduction. -/
theorem rational_reread :
    (extractedTransition (chartIso ℚ (lineUnit (mixed ℚ)))).val.snd (1 : ℤ) = 1 := by
  rw [reread_transition, mixed_transition]
  change ((T 1 - T (-1) : LaurentPolynomial ℚ) (1 : ℤ)) = 1
  change (T 1 : LaurentPolynomial ℚ) (1 : ℤ) -
    (T (-1) : LaurentPolynomial ℚ) (1 : ℤ) = 1
  norm_num [LaurentPolynomial.T_apply]

end
end GLC1.ProjectiveLine.Effective
