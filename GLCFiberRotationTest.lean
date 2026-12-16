import GLCFiberRotationPushout
import GLCCospanSign

/-! # The actual track of the initial cocone on the rational line -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberRotation
open FiberCone
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G : CochainComplex A ℤ}
variable (k : Type u) [Field k] [Linear k A]
open Simplicial SimplicialCategory CoherentNerve
variable (f : F ⟶ G) [HasHomotopyCofiber f] [HasHomotopyCofiber (π f)]
local notation "p" => π f
local notation "i" => mappingCone.inr (π f)
open scoped ZeroObject
open CoherentNerve.Span CoherentNerve.Span.Under
open FiberCone.Cospan.Terminal
variable [HasZeroObject (CochainComplex A ℤ)]

def track : (mappingModule k (obj f) G) _⦋1⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  trianglePath (C := CochainComplex A ℤ) (original k f).left

theorem track_eq : track k f = fiberPath f k := by
  letI := mappingSimplicialCategory (A := A) k
  have e : (original k f).left = fiberTriangle f k := (original_faces k f).1
  have h {x y : (mappingNerve (A := A) k) _⦋2⦌} (a : x = y) :
      HEq (trianglePath (C := CochainComplex A ℤ) x) (trianglePath (C := CochainComplex A ℤ) y) := by
    subst y
    rfl
  have hh := h e
  exact eq_of_heq (hh.trans (heq_of_eq (fiberTriangle_path f k)))

theorem track_read :
    (simplexRead k (obj f) G 1).hom (track k f) = trace f := by
  rw [track_eq,fiberPath_read]

/-- Evaluate on the unnegated second summand. -/
theorem track_sign :
    (mappingCone.inr f).f 0 ≫ ((simplexRead k (obj f) G 1).hom (track k f)).v 1 0 (by decide) =
      -(𝟙 (G.X 0)) := by
  rw [track_read,trace,Cochain.mk_v,comp_neg]
  exact congrArg Neg.neg (mappingCone.inr_f_snd_v f 0)

open FiberCone.Cospan (line z)

theorem loop_faces :
    let X := mappingModule ℚ (obj z) line
    (X.δ 1).hom (track ℚ z) = 0 ∧ (X.δ 0).hom (track ℚ z) = 0 := by
  dsimp only
  rw [track_eq,fiberPath_src,fiberPath_tgt,show π z ≫ z = 0 from comp_zero,map_zero]
  exact ⟨rfl,rfl⟩

theorem line_sign :
    let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
    let a := ((simplexRead ℚ (obj z) line 1).hom (track ℚ z)).v 1 0 (by decide)
    let c := (e.inv ≫ (mappingCone.inr z).f 0 ≫ a ≫ e.hom).hom (1 : ℚ)
    c = -1 ∧ c ≠ 0 ∧ c ≠ 1 := by
  dsimp only
  rw [← Category.assoc ((mappingCone.inr z).f 0),track_sign,neg_comp,comp_neg,
    Category.id_comp,Iso.inv_hom_id]
  change -(1 : ℚ) = -1 ∧ -(1 : ℚ) ≠ 0 ∧ -(1 : ℚ) ≠ 1
  norm_num

theorem track_nondegenerate (x : (mappingModule ℚ (obj z) line) _⦋0⦌) :
    ((mappingModule ℚ (obj z) line).σ 0).hom x ≠ track ℚ z := by
  intro h
  have e := line_sign.2.1
  dsimp only at e
  rw [← h,simplexRead_degenerate,Cochain.zero_v,zero_comp,comp_zero,comp_zero] at e
  exact e rfl

theorem signed_pushout :
    RightInitial (original ℚ z) ∧
    (∀ x, ((mappingModule ℚ (obj z) line).σ 0).hom x ≠ track ℚ z) ∧
    (let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
     let a := ((simplexRead ℚ (obj z) line 1).hom (track ℚ z)).v 1 0 (by decide)
     (e.inv ≫ (mappingCone.inr z).f 0 ≫ a ≫ e.hom).hom (1 : ℚ) = -1) :=
  ⟨original_initial ℚ z,track_nondegenerate,line_sign.1⟩

end GLCFoundations.FiberRotation
