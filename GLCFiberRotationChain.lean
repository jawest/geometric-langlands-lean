import GLCRotationChain

/-! # The signed comparison from the cone of a fiber projection

The section uses the negative second summand of the shifted cone.
The first summand supplies the homotopy on the other composite.
-/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberRotation
open FiberCone
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G : CochainComplex A ℤ}
open ConeRotation (pair pair_π pair_trace detect)
variable (f : F ⟶ G) [HasHomotopyCofiber f]
local notation "p" => π f

def second : Cochain G (obj f) 1 := pair f 0 (Cochain.ofHom (𝟙 G))
def first : Cochain F (obj f) 0 := pair f (Cochain.ofHom (𝟙 F)) 0

theorem second_d : δ 1 2 (second f) = 0 := by
  apply detect f
  · rw [← δ_comp_ofHom,second,pair_π,δ_zero,Cochain.zero_comp]
  have h := δ_comp (second f) (trace f) (add_neg_cancel 1) 2 0 1 rfl rfl (neg_add_cancel _)
  rw [trace_d,Int.negOnePow_neg,Int.negOnePow_one,Units.neg_smul,one_smul,
    Cochain.ofHom_comp,← Cochain.comp_assoc_of_second_is_zero_cochain,second,
    pair_π,Cochain.zero_comp,zero_add,pair_trace,δ_ofHom] at h
  rw [Cochain.zero_comp,second]
  exact neg_eq_zero.mp h.symm

theorem first_d :
    δ 0 1 (first f) = (Cochain.ofHom f).comp (second f) (zero_add _) := by
  apply detect f
  · rw [← δ_comp_ofHom,first,pair_π,δ_ofHom,Cochain.comp_assoc_of_first_is_zero_cochain,
      second,pair_π,Cochain.comp_zero]
  have h := δ_zero_cochain_comp (first f) (trace f) 0 (neg_add_cancel _)
  rw [trace_d,Int.negOnePow_neg,Int.negOnePow_one,Units.neg_smul,one_smul,
    Cochain.ofHom_comp,← Cochain.comp_assoc_of_second_is_zero_cochain,first,
    pair_π,Cochain.id_comp,pair_trace,δ_zero,← sub_eq_add_neg] at h
  rw [Cochain.comp_assoc_of_first_is_zero_cochain,second,pair_trace,Cochain.comp_id,first]
  exact (sub_eq_zero.mp h.symm).symm

theorem split :
    (Cochain.ofHom p).comp (first f) (zero_add _) +
      (trace f).comp (second f) (neg_add_cancel 1) = Cochain.ofHom (𝟙 (obj f)) := by
  apply detect f
  · rw [Cochain.add_comp,Cochain.comp_assoc_of_first_is_zero_cochain,first,pair_π,
      Cochain.comp_id,Cochain.comp_assoc_of_third_is_zero_cochain,second,pair_π,
      Cochain.comp_zero,add_zero,Cochain.id_comp]
  rw [Cochain.add_comp,Cochain.comp_assoc_of_first_is_zero_cochain,first,pair_trace,
    Cochain.comp_zero,zero_add (_ : Cochain (obj f) G (-1)),
    Cochain.comp_assoc _ _ _ (neg_add_cancel 1) (add_neg_cancel 1)
      (by decide),second,pair_trace,Cochain.comp_id,Cochain.id_comp]

variable [HasHomotopyCofiber (π f)]

def comparison : mappingCone p ⟶ G := mappingCone.desc p (trace f) f (trace_d f)

theorem inr_comparison : mappingCone.inr p ≫ comparison f = f :=
  mappingCone.inr_desc _ _ _ _

theorem inl_comparison :
    (mappingCone.inl p).comp (Cochain.ofHom (comparison f)) (add_zero _) = trace f :=
  mappingCone.inl_desc _ _ _ _

def lift : G ⟶ mappingCone p :=
  Cocycle.homOf (Cocycle.mk ((second f).comp (mappingCone.inl p) (add_neg_cancel 1)) 1 rfl
    (by
      rw [δ_comp _ _ _ 2 0 1 rfl rfl (neg_add_cancel _),mappingCone.δ_inl,
        second_d,Cochain.zero_comp,smul_zero,add_zero,Cochain.ofHom_comp,
        ← Cochain.comp_assoc_of_second_is_zero_cochain,second,pair_π,Cochain.zero_comp]))

theorem lift_cochain :
    Cochain.ofHom (lift f) = (second f).comp (mappingCone.inl p) (add_neg_cancel 1) := by
  rw [lift,Cocycle.cochain_ofHom_homOf_eq_coe]
  rfl

theorem lift_comparison : lift f ≫ comparison f = 𝟙 G := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp,lift_cochain,Cochain.comp_assoc_of_third_is_zero_cochain,
    inl_comparison,second,pair_trace]

def correction : Cochain F (mappingCone p) (-1) :=
  (first f).comp (mappingCone.inl p) (zero_add _)

theorem correction_d :
    δ (-1) 0 (correction f) + Cochain.ofHom (f ≫ lift f) = Cochain.ofHom (mappingCone.inr p) := by
  rw [correction,δ_zero_cochain_comp _ _ _ (neg_add_cancel _),mappingCone.δ_inl,first_d,
    Int.negOnePow_neg,Int.negOnePow_one,Units.neg_smul,one_smul,Cochain.ofHom_comp,
    ← Cochain.comp_assoc_of_second_is_zero_cochain,first,pair_π,Cochain.id_comp,
    Cochain.comp_assoc_of_first_is_zero_cochain,Cochain.ofHom_comp,lift_cochain,
    neg_add_cancel_right]

def homotopy : Homotopy (𝟙 (mappingCone p)) (comparison f ≫ lift f) :=
  mappingCone.descHomotopy p _ _ 0 (correction f) (by
    rw [δ_zero,zero_add,Cochain.comp_id,Cochain.ofHom_comp,
      ← Cochain.comp_assoc_of_second_is_zero_cochain,inl_comparison,lift_cochain,
      correction,← Cochain.comp_assoc_of_first_is_zero_cochain,
      ← Cochain.comp_assoc _ _ _ (neg_add_cancel 1) (add_neg_cancel 1) (by decide),
      ← Cochain.add_comp,split,Cochain.id_comp]) (by
    rw [Category.comp_id,← Category.assoc,inr_comparison,correction_d])

def equivalence : HomotopyEquiv (mappingCone p) G where
  hom := comparison f
  inv := lift f
  homotopyHomInvId := (homotopy f).symm
  homotopyInvHomId := by rw [lift_comparison]

end GLCFoundations.FiberRotation
