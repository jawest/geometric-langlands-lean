import GLCSquarePost

/-! # Comparing the same family by its first vertex -/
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
variable (t : ℚ)
local instance : SimplicialCategory (CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  mappingSimplicialCategory ℚ
open ConeTrack
open ConeRotation (constant constant_face strict_triangle)
local notation "j" => mappingCone.inr z

def scalar : line ⟶ line := t • 𝟙 line

theorem scalar_iso : IsIso (classOf N (edge (scalar t))) ↔ t ≠ 0 := by
  erw [ConeRotation.gen_iff (X := N) (qedge (scalar t))]
  change IsIso (gen (scalar t)) ↔ _
  constructor
  · rintro h rfl
    obtain ⟨u,hu⟩ := gen_surjective (inv (gen (scalar 0)))
    have e : gen (scalar 0 ≫ u) = gen (𝟙 line) := by
      rw [gen_comp,hu,IsIso.hom_inv_id,gen_id]
    obtain ⟨w⟩ := (mappingGen_eq_iff ℚ _ _).mp e
    obtain ⟨v,hv⟩ := Cochain.equivHomotopy _ _ w
    have a := Cochain.congr_v hv 0 0 (by decide)
    rw [Cochain.add_v,δ_v (-1) 0 (by decide) _ 0 0 (by decide) (-1) 1 (by decide) (by decide),
      Int.negOnePow_zero,one_smul,show line.d (-1) 0 = 0 from rfl,show line.d 0 1 = 0 from rfl,
      comp_zero,zero_comp,add_zero (_ : line.X 0 ⟶ line.X 0),zero_add (_ : line.X 0 ⟶ line.X 0),scalar,zero_smul,
      zero_comp,Cochain.ofHom_zero,Cochain.zero_v,Cochain.ofHom_v,id_f] at a
    let i := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
    have d : (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 𝟙 _ := by
      simpa using congrArg (fun m => i.inv ≫ m ≫ i.hom) a
    exact zero_ne_one (α := ℚ) (congrArg (fun m => ModuleCat.Hom.hom m (1 : ℚ)) d)
  intro h
  refine ⟨gen (scalar t⁻¹),?_,?_⟩
  · rw [← gen_comp,scalar,scalar,Linear.smul_comp,Category.id_comp,smul_smul,
      mul_inv_cancel₀ h,one_smul,gen_id]
  rw [← gen_comp,scalar,scalar,Linear.smul_comp,Category.id_comp,smul_smul,
    inv_mul_cancel₀ h,one_smul,gen_id]

theorem scalar_path : Three.pre (scalar t) (conePath ℚ z) = path t := by
  apply edge_ext ℚ C
  · have h := Three.pre_end (scalar t) (conePath ℚ z) 1 _ canonical_start
    rw [comp_zero] at h
    exact h.trans (path_start t).symm
  have e : Cochain.ofHom (scalar t) = t • Cochain.ofHom (𝟙 line) := by
    apply Cochain.ext
    intro p q h
    obtain rfl : q = p := by omega
    rw [Cochain.smul_v,Cochain.ofHom_v,Cochain.ofHom_v]
    rfl
  rw [ConeRotation.pre_read,conePath_read,path_read,e,Cochain.smul_comp,Cochain.id_comp]

theorem pre_witness :
    ∃ a b, Pre (family t) (ConeTrack.cocone ℚ z) a b ∧ root a = edge (scalar t) := by
  let u : line ⟶ (0 : CochainComplex (ModuleCat ℚ) ℤ) := 0
  let v : (0 : CochainComplex (ModuleCat ℚ) ℤ) ⟶ C := 0
  have x := ConeRotation.whisker_faces (scalar t) z j _ canonical_end _ canonical_start
    z (show scalar t ≫ z = z from comp_zero) _ (scalar_path t) (path_end t)
  have h : Three.pre (scalar t) (constant (u ≫ v)) = constant (u ≫ v) := by
    rw [ConeRotation.constant_pre,← Category.assoc,show scalar t ≫ u = u from comp_zero]
  have y := ConeRotation.whisker_faces (scalar t) u v _ (constant_face (u ≫ v) 0)
    _ (constant_face _ 1) u (show scalar t ≫ u = u from comp_zero) _ h (constant_face _ 0)
  refine ⟨(ConeRotation.diagram (scalar t) z j _ canonical_end).tetrahedron,
    (ConeRotation.diagram (scalar t) u v _ (constant_face _ 0)).tetrahedron,
    ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact x.2.2.1.trans ((congrArg (triangle (scalar t))
      (show u ≫ v = 0 from zero_comp)).symm.trans y.2.2.1.symm)
  · exact x.2.1.trans (triangles t).1.symm
  · exact y.2.1.trans ((strict_triangle u v).trans (triangles t).2.symm)
  · exact x.1.trans (cocone_triangles ℚ z).1.symm
  · exact y.1.trans ((strict_triangle u v).trans (cocone_triangles ℚ z).2.symm)
  exact (congrArg (N.δ 2) x.2.2.2).trans (triangle_faces (scalar t) z).1

theorem family_pullback : IsPullback (family t) ↔ t ≠ 0 := by
  obtain ⟨a,b,h,e⟩ := pre_witness t
  rw [pullback_test ℚ h (cone_pullback ℚ z),e]
  exact scalar_iso t

/-- All five edges are constant in the parameter. Both universal
properties detect exactly the nonzero coefficients of the track. -/
theorem signed_test :
    coefficient (-1) = -1 ∧ coefficient 0 = 0 ∧
    IsPushout (family (-1)) ∧ IsPullback (family (-1)) ∧
    ¬ IsPushout (family 0) ∧ ¬ IsPullback (family 0) := by
  rw [coefficient_eq,coefficient_eq,family_pushout,family_pullback,family_pushout,family_pullback]
  norm_num

end Rational
end GLCFoundations.Square
