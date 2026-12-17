import GLCProjectiveEffectiveInverse
import GLCProjectiveKLineTransport
import GLCProjectiveKLineMaps

/-! Reuse the actual framed reconstruction. The supplied target and the Kähler matching sheaf both represent tensor by the universal relative line, and the comparison is the induced tensor map. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
open GLCAffineCartier.Forms (PairAt Bilinear IsTensor tensor_of_frames)
namespace GLC1.ProjectiveLine.KLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KUniversal Cohomology
variable {k : Type u} [Field k]
local notation "Z" => space k
local notation "S₀" => sectionsForms (base k)

section
variable {Q F : (space k).Modules} (x : Line k .geometric false)
    (a : Q ≅ sectionsLine x) (c : F ≅ sectionsForms x)

theorem chart_target (i : Side.{u}) :
    (pull (chart k i)).map (c ≪≫ DualForms.comparison x).hom ≫
      (DualForms.chartRestriction x i).hom =
    (pull (chart k i)).map c.hom ≫ (chartIso k (formUnit x) i).hom ≫
      (DualForms.chartIsoK k i).hom := by
  simp only [DualForms.chartRestriction, Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← Category.assoc ((pull (chart k i)).map (DualForms.comparison x).hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem compare (d : underlying Q ⟶ underlying F)
    (h : d ≫ forgetMap c.hom = forgetMap a.hom ≫ nabla x) :
    d ≫ forgetMap (c ≪≫ DualForms.comparison x).hom =
      forgetMap a.hom ≫ DualForms.connectionK x := by
  unfold DualForms.connectionK
  rw [Iso.trans_hom, show forgetMap (c.hom ≫ (DualForms.comparison x).hom) =
    forgetMap c.hom ≫ forgetMap (DualForms.comparison x).hom from Functor.map_comp _ _ _,
    ← Category.assoc, h, Category.assoc]
end

open GLCAffineCartier.Signed (onSecond)
variable {Q F : (space k).Modules}
  (q : ∀ i : Side.{u}, (pull (chart k i)).obj Q ≅ dualChartLine k)
  (f : ∀ i : Side.{u}, (pull (chart k i)).obj F ≅ dualChartLine k)

/-- Same inputs as Effective.realize_presented. No tensor representation
or horizontal comparison is supplied. The original operator itself
satisfies the all-open Leibniz law for the universal differential. -/
theorem realize_intrinsic (A : DualNumber (k[X] × k[X]))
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
      ∃ (a : Q ≅ sectionsLine x) (c : F ≅ DualForms.target x),
        (∀ i, (pull (chart k i)).map a.hom ≫ (chartIso k (lineUnit x) i).hom = (q i).hom) ∧
        (∀ i, (pull (chart k i)).map c.hom ≫ (DualForms.chartRestriction x i).hom =
          (f i).hom ≫ (DualForms.chartIsoK k i).hom) ∧
        d ≫ forgetMap c.hom = forgetMap a.hom ≫ DualForms.connectionK x ∧
        ∃ (B : Bilinear (omega k) Q F) (C : Bilinear (omega k) (sectionsLine x) (DualForms.target x))
          (hb : IsTensor B), IsTensor C ∧ Law (differential k) d B ∧
          Law (differential k) (DualForms.connectionK x) C ∧
          c.hom = (hb _ (onSecond C a.hom)).exists.choose := by
  obtain ⟨x,hx,hxA,a,c,ha,hc,h⟩ := realize_presented q f A hn hA hI hf d hd
  let e := c ≪≫ DualForms.comparison x
  have sq := KLine.compare x a c d h
  refine ⟨x,hx,hxA,a,e,ha,?_,sq,?_⟩
  · intro i
    rw [show e = c ≪≫ DualForms.comparison x from rfl, chart_target, ← Category.assoc, hc]
  · obtain ⟨B,hb,lb⟩ := KLine.recover (differential k) a e sq (intrinsic_connection x)
    obtain ⟨C,hC,lC⟩ := intrinsic_connection x
    exact ⟨B,C,hb,hC,lb,lC,KLine.tensor_unique hb lb lC a.hom e.hom sq⟩

end
end GLC1.ProjectiveLine.KLine
