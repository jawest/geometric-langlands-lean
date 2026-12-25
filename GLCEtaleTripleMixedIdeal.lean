import GLCEtaleLeftJets
import GLCTripleJetsGenerators

open scoped TensorProduct
open GLCJet.SecondDiagonal
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 210000

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

def tripleOriginalToMixed : Three k A →ₐ[k] B ⊗[k] (A ⊗[k] A) :=
  Algebra.TensorProduct.map ((Algebra.ofId A B).restrictScalars k) (AlgHom.id k _)

def tripleMixedFold : B ⊗[k] (A ⊗[k] A) →ₐ[k] B :=
  (collapse k B).comp (replaceAwayFromLeft k A B)

def tripleExtendedIdeal : Ideal (B ⊗[k] (A ⊗[k] A)) :=
  (totalIdeal k A).map (tripleOriginalToMixed k A B).toRingHom

def mixedPoint0 (b : B) : B ⊗[k] (A ⊗[k] A) := b ⊗ₜ[k] ((1:A) ⊗ₜ[k] (1:A))
def mixedPoint1 (a : A) : B ⊗[k] (A ⊗[k] A) := (1:B) ⊗ₜ[k] (a ⊗ₜ[k] (1:A))
def mixedPoint2 (a : A) : B ⊗[k] (A ⊗[k] A) := (1:B) ⊗ₜ[k] ((1:A) ⊗ₜ[k] a)

theorem triple_extended_endpoints (a : A) :
    Ideal.Quotient.mk (tripleExtendedIdeal k A B) (mixedPoint1 k A B a) =
      Ideal.Quotient.mk _ (mixedPoint0 k A B (algebraMap A B a)) ∧
    Ideal.Quotient.mk (tripleExtendedIdeal k A B) (mixedPoint2 k A B a) =
      Ideal.Quotient.mk _ (mixedPoint0 k A B (algebraMap A B a)) := by
  constructor
  · apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    have he := Ideal.mem_map_of_mem (tripleOriginalToMixed k A B).toRingHom
      (gen_le_total k A (diff1_in_gen k A a))
    change tripleOriginalToMixed k A B (diff1 k A a) ∈ tripleExtendedIdeal k A B at he
    simpa only [diff1, map_sub, tripleOriginalToMixed,point1,point0,
      AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply,map_one,
      mixedPoint1,mixedPoint0, AlgHom.coe_toRingHom] using he
  · apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    have he := Ideal.mem_map_of_mem (tripleOriginalToMixed k A B).toRingHom
      (gen_le_total k A (diff2_in_gen k A a))
    change tripleOriginalToMixed k A B (diff2 k A a) ∈ tripleExtendedIdeal k A B at he
    simpa only [diff2, map_sub,tripleOriginalToMixed,point2,point0,
      AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply,map_one,
      mixedPoint2,mixedPoint0, AlgHom.coe_toRingHom] using he

theorem triple_mixedFold_tmul (b : B) (a c : A) :
    tripleMixedFold k A B (b ⊗ₜ[k] (a ⊗ₜ[k] c)) =
      b * ((algebraMap A B a) * (algebraMap A B c)) := by
  unfold tripleMixedFold
  rw [AlgHom.comp_apply,replaceAwayFromLeft_tmul,collapse_tmul]

theorem triple_mixed_quotient_factors :
    Ideal.Quotient.mkₐ k (tripleExtendedIdeal k A B) =
      ((Ideal.Quotient.mkₐ k (tripleExtendedIdeal k A B)).comp
        Algebra.TensorProduct.includeLeft).comp (tripleMixedFold k A B) := by
  apply Algebra.TensorProduct.ext'
  intro b ac
  induction ac using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    let q := Ideal.Quotient.mkₐ k (tripleExtendedIdeal k A B)
    change q (b ⊗ₜ[k] (a ⊗ₜ[k] c)) =
      q (mixedPoint0 k A B (tripleMixedFold k A B (b ⊗ₜ[k] (a ⊗ₜ[k] c))))
    have ep : mixedPoint0 k A B b * (mixedPoint1 k A B a * mixedPoint2 k A B c) =
        b ⊗ₜ[k] (a ⊗ₜ[k] c) := by
      simp only [mixedPoint0,mixedPoint1,mixedPoint2,Algebra.TensorProduct.tmul_mul_tmul,
        mul_one,one_mul]
    rw [triple_mixedFold_tmul, ← ep, map_mul, map_mul]
    have h := triple_extended_endpoints k A B
    have ha : q (mixedPoint1 k A B a) = q (mixedPoint0 k A B (algebraMap A B a)) := (h a).1
    have hc : q (mixedPoint2 k A B c) = q (mixedPoint0 k A B (algebraMap A B c)) := (h c).2
    rw [ha,hc,← map_mul,← map_mul]
    simp only [mixedPoint0, Algebra.TensorProduct.tmul_mul_tmul,mul_one]
  | add a c ha hc =>
    simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (·+·) ha hc

theorem tripleMixedFold_original : (tripleMixedFold k A B).comp (tripleOriginalToMixed k A B) =
    ((Algebra.ofId A B).restrictScalars k).comp (collapse k A) := by
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    simp only [AlgHom.comp_apply, tripleOriginalToMixed, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply, triple_mixedFold_tmul,
      collapse_tmul, map_mul]
  | add b c hb hc =>
    simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (·+·) hb hc

theorem tripleLeftMixedIdeal_eq_extended :
    tripleLeftMixedIdeal k A B = tripleExtendedIdeal k A B := by
  have eq : tripleLeftMixedIdeal k A B = RingHom.ker (tripleMixedFold k A B).toRingHom := rfl
  rw [eq]
  apply le_antisymm
  · intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := DFunLike.congr_fun (triple_mixed_quotient_factors k A B) z
    change tripleMixedFold k A B z = 0 at hz
    change Ideal.Quotient.mk _ z =
      Ideal.Quotient.mk (tripleExtendedIdeal k A B) (mixedPoint0 k A B (tripleMixedFold k A B z)) at h
    rw [h,hz,mixedPoint0,TensorProduct.zero_tmul,map_zero]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change tripleMixedFold k A B (tripleOriginalToMixed k A B z) = 0
    have h := DFunLike.congr_fun (tripleMixedFold_original k A B) z
    change tripleMixedFold k A B (tripleOriginalToMixed k A B z) =
      algebraMap A B (collapse k A z) at h
    change collapse k A z = 0 at hz
    rw [h,hz,map_zero]

end
end GLCJet.EtaleTensor
