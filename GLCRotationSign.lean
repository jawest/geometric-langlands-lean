import GLCRotationFull
import GLCCospanSign

/-! # The sign of the rotation on the rational line

For the zero endomorphism both endpoints of the path vanish.
Its signed fiber coordinate gives −1 and the coherent track gives +1.
-/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeRotation
open FiberCone
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G K : CochainComplex A ℤ}

variable (k : Type u) [Field k] [Linear k A]
open Simplicial SimplicialCategory CoherentNerve
variable (f : F ⟶ G) [HasHomotopyCofiber f] [HasHomotopyCofiber (mappingCone.inr f)]
local notation "g" => mappingCone.inr f
local notation "P" => FiberCone.obj (mappingCone.inr f)

theorem comparison_snd (i : ℤ) :
    (comparison f).f i ≫ (mappingCone.snd g).v (i + -1) (i + -1) (add_zero _) =
      -(mappingCone.inl f).v i (i + -1) rfl := by
  have e := Cochain.congr_v (comparison_trace f) i (i + -1) rfl
  rw [Cochain.comp_v _ _ _ i i _ (add_zero _) rfl,Cochain.ofHom_v,trace,
    Cochain.mk_v,comp_neg] at e
  rw [← e,neg_neg]

def pulledTrack : (mappingModule k F (mappingCone f)) _⦋1⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  Three.pre (comparison f) (trianglePath (C := CochainComplex A ℤ) (fiberTriangle g k))

theorem pulledTrack_read :
    (simplexRead k F (mappingCone f) 1).hom (pulledTrack k f) = mappingCone.inl f := by
  letI := mappingSimplicialCategory (A := A) k
  unfold pulledTrack
  rw [pre_trianglePath,ConeTrack.coneTriangle_path]
  exact ConeTrack.conePath_read k f

open FiberCone.Cospan (line z)

theorem loop_faces :
    let X := mappingModule ℚ line (mappingCone z)
    (X.δ 1).hom (pulledTrack ℚ z) = 0 ∧ (X.δ 0).hom (pulledTrack ℚ z) = 0 := by
  letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
  unfold pulledTrack
  rw [pre_trianglePath,ConeTrack.coneTriangle_path]
  refine ⟨ConeTrack.conePath_src ℚ z,?_⟩
  rw [ConeTrack.conePath_tgt,show z ≫ mappingCone.inr z = 0 from zero_comp,map_zero]

theorem line_sign :
    let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
    let i := mappingCone.inr z
    let x := (comparison z).f 0 ≫ (mappingCone.snd i).v (-1) (-1) (add_zero _)
    let y := ((simplexRead ℚ line (mappingCone z) 1).hom (pulledTrack ℚ z)).v 0 (-1) (by decide)
    let p := (mappingCone.fst z).1.v (-1) 0 (by decide)
    let a := (e.inv ≫ x ≫ p ≫ e.hom).hom (1 : ℚ)
    let b := (e.inv ≫ y ≫ p ≫ e.hom).hom (1 : ℚ)
    a = -1 ∧ b = 1 ∧ a ≠ b ∧ b ≠ 0 := by
  dsimp only
  have h : (comparison z).f 0 ≫ (mappingCone.snd (mappingCone.inr z)).v (-1) (-1) (add_zero _) =
      -(mappingCone.inl z).v 0 (-1) (by decide) := comparison_snd z 0
  rw [h,
    pulledTrack_read,neg_comp,mappingCone.inl_v_fst_v_assoc,comp_neg,Iso.inv_hom_id]
  change -(1 : ℚ) = -1 ∧ (1 : ℚ) = 1 ∧ -(1 : ℚ) ≠ 1 ∧ (1 : ℚ) ≠ 0
  norm_num

theorem loop_nonzero : pulledTrack ℚ z ≠ 0 := by
  intro h
  have e := line_sign
  dsimp only at e
  rw [h,map_zero,Cochain.zero_v,zero_comp,comp_zero] at e
  exact e.2.2.2 rfl

end GLCFoundations.ConeRotation
