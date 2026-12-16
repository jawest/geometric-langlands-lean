import GLCSquareCriterion
import GLCCospanSign

/-! # Rescaling only the shifted summand of the rational zero cone -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
namespace Rational
open HomologicalComplex CochainComplex CochainComplex.HomComplex Preadditive SimplicialCategory
open FiberCone.Cospan (line z)
open scoped ZeroObject
abbrev N := mappingNerve (A := ModuleCat.{0} ℚ) ℚ
abbrev C := mappingCone z
variable (t : ℚ)

def scale : C ⟶ C :=
  mappingCone.desc z (t • mappingCone.inl z) (mappingCone.inr z) (by
    rw [δ_smul,mappingCone.δ_inl,show z ≫ mappingCone.inr z = 0 from zero_comp,
      Cochain.ofHom_zero,smul_zero])

theorem scale_left :
    (mappingCone.inl z).comp (Cochain.ofHom (scale t)) (add_zero _) = t • mappingCone.inl z :=
  mappingCone.inl_desc _ _ _ _

theorem scale_right : mappingCone.inr z ≫ scale t = mappingCone.inr z :=
  mappingCone.inr_desc _ _ _ _

theorem scale_mul (s : ℚ) : scale t ≫ scale s = scale (t*s) := by
  apply Cochain.ofHom_injective
  apply (mappingCone.ext_cochain_from_iff z (-1) 0 (by decide)).mpr
  constructor
  · rw [Cochain.ofHom_comp,← Cochain.comp_assoc_of_second_is_zero_cochain,scale_left,
      Cochain.smul_comp,scale_left,scale_left,mul_smul]
  rw [← Cochain.ofHom_comp,← Cochain.ofHom_comp,← Category.assoc,scale_right,scale_right,
    scale_right]

theorem scale_one : scale 1 = 𝟙 C := by
  apply Cochain.ofHom_injective
  apply (mappingCone.ext_cochain_from_iff z (-1) 0 (by decide)).mpr
  constructor
  · rw [scale_left,one_smul,Cochain.comp_id]
  rw [← Cochain.ofHom_comp,scale_right,Cochain.comp_id]

theorem survives : ¬ Nonempty (Homotopy (scale 0) (𝟙 C)) := by
  rintro ⟨w⟩
  obtain ⟨v,h⟩ := Cochain.equivHomotopy _ _ w
  have a := Cochain.congr_v h (-1) (-1) (by decide)
  rw [Cochain.add_v,δ_v (-1) 0 (by decide) _ (-1) (-1) (by decide) (-2) 0
    (by decide) (by decide),Int.negOnePow_zero,one_smul,Cochain.ofHom_v,Cochain.ofHom_v,
    id_f] at a
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  have b := congrArg (fun m => (mappingCone.inl z).v 0 (-1) (by decide) ≫ m ≫
    (mappingCone.fst z).1.v (-1) 0 (by decide)) a
  dsimp only at b
  rw [add_comp,add_comp,Category.assoc,mappingCone.d_fst_v z _ _ _ (by decide) (by decide),
    show line.d (-1) 0 = 0 from rfl,comp_zero,neg_zero,comp_zero,zero_add (_ : C.X (-1) ⟶ line.X 0),comp_add,Category.assoc,
    mappingCone.inl_v_d_assoc z 0 (-1) 1 (by decide) (by decide),
    show z.f 0 = 0 from rfl,show line.d 0 1 = 0 from rfl,zero_comp,zero_comp,sub_zero,
    zero_comp,zero_add (_ : line.X 0 ⟶ line.X 0),Category.id_comp,mappingCone.inl_v_fst_v,← Category.assoc,scale,
    mappingCone.inl_v_desc_f,zero_smul,Cochain.zero_v,zero_comp] at b
  have d : (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 𝟙 _ := by
    simpa using congrArg (fun m => e.inv ≫ m ≫ e.hom) b
  exact zero_ne_one (α := ℚ) (congrArg (fun m => ModuleCat.Hom.hom m (1 : ℚ)) d)

theorem scale_iso :
    letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
    IsIso (classOf N (edge (scale t))) ↔ t ≠ 0 := by
  letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
  erw [ConeRotation.gen_iff (X := N) (qedge (scale t))]
  change IsIso (gen (scale t)) ↔ _
  constructor
  · rintro h rfl
    have w : gen (scale 0) = gen (𝟙 C) := by
      apply (cancel_mono (gen (scale 0))).mp
      rw [← gen_comp,scale_mul,mul_zero,gen_id,Category.id_comp]
    exact survives ((mappingGen_eq_iff ℚ _ _).mp w)
  intro h
  refine ⟨gen (scale t⁻¹),?_,?_⟩
  · rw [← gen_comp,scale_mul,mul_inv_cancel₀ h,scale_one,gen_id]
  rw [← gen_comp,scale_mul,inv_mul_cancel₀ h,scale_one,gen_id]

end Rational
end GLCFoundations.Square
