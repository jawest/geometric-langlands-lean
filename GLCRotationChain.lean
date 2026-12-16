import GLCFiberCone

/-!
# Recovering F as the fiber of G → Cone(f)

Use the coordinates (projection, trace) of a shifted cone. The trace
is the negative of the ordinary second component. The comparison
strictly preserves both f and its degree −1 nullhomotopy.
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

section
variable (g : F ⟶ G) [HasHomotopyCofiber g] {n : ℤ}
  (a : Cochain K F n) (b : Cochain K G (n + -1))

def pair : Cochain K (obj g) n :=
  (mappingCone.liftCochain g a (-b) (by omega)).rightShift (-1) n rfl

theorem pair_π : (pair g a b).comp (Cochain.ofHom (π g)) (add_zero _) = a := by
  apply Cochain.ext
  intro p q h
  rw [Cochain.comp_v _ _ _ p q q h (add_zero _),Cochain.ofHom_v,pair,
    Cochain.rightShift_v _ _ _ _ p q h (q + -1) (by omega)]
  simp only [CochainComplex.shiftFunctorObjXIso,XIsoOfEq_rfl,Iso.refl_inv,
    Category.comp_id,π,mappingCone.liftCochain_v_fst_v]

theorem pair_trace : (pair g a b).comp (trace g) rfl = b := by
  apply Cochain.ext
  intro p q h
  obtain rfl : q = p + n + -1 := by omega
  rw [Cochain.comp_v _ _ _ p (p+n) _ rfl rfl,pair,
    Cochain.rightShift_v _ _ _ _ p (p+n) rfl (p + n + -1) h]
  simp only [CochainComplex.shiftFunctorObjXIso,XIsoOfEq_rfl,Iso.refl_inv,
    Category.comp_id,trace,Cochain.mk_v,comp_neg,mappingCone.liftCochain_v_snd_v,
    Cochain.neg_v,neg_neg]

theorem detect {x y : Cochain K (obj g) n}
    (h : x.comp (Cochain.ofHom (π g)) (add_zero _) =
      y.comp (Cochain.ofHom (π g)) (add_zero _))
    (e : x.comp (trace g) rfl = y.comp (trace g) rfl) : x = y := by
  apply Cochain.ext
  intro p q hp
  apply mappingCone.ext_to g (q + -1) q (by omega)
  · have u := Cochain.congr_v h p q hp
    rw [Cochain.comp_v _ _ _ p q q hp (add_zero _),Cochain.ofHom_v,
      Cochain.comp_v _ _ _ p q q hp (add_zero _),Cochain.ofHom_v] at u
    exact u
  have u := Cochain.congr_v e p (q + -1) (by omega)
  rw [Cochain.comp_v _ _ _ p q _ hp rfl,Cochain.comp_v _ _ _ p q _ hp rfl,
    trace,Cochain.mk_v,comp_neg,comp_neg,neg_inj] at u
  exact u

end
variable (f : F ⟶ G) [HasHomotopyCofiber f] [HasHomotopyCofiber (mappingCone.inr f)]
local notation "g" => mappingCone.inr f
local notation "P" => obj (mappingCone.inr f)

def comparison : F ⟶ P :=
  Cocycle.homOf ((mappingCone.liftCocycle g (Cocycle.ofHom f) (-(mappingCone.inl f))
    (neg_add_cancel 1) (by
      change δ _ _ _ + (Cochain.ofHom f).comp _ _ = 0
      rw [δ_neg,mappingCone.δ_inl,Cochain.ofHom_comp,neg_add_cancel])).rightShift (-1) 0 rfl)

theorem comparison_cochain :
    Cochain.ofHom (comparison f) = pair g (Cochain.ofHom f) (mappingCone.inl f) := by
  rw [comparison,Cocycle.cochain_ofHom_homOf_eq_coe]
  rfl

theorem comparison_π : comparison f ≫ π g = f := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp,comparison_cochain,pair_π]

theorem comparison_trace :
    (Cochain.ofHom (comparison f)).comp (trace g) (zero_add _) = mappingCone.inl f := by
  rw [comparison_cochain]
  exact pair_trace _ _ _


def retraction : P ⟶ F :=
  Cocycle.homOf (Cocycle.mk ((trace g).comp (mappingCone.fst f).1 (neg_add_cancel 1)) 1 rfl
    (by
      rw [δ_comp _ _ _ 0 2 1 rfl (neg_add_cancel _) rfl,trace_d,Cocycle.δ_eq_zero,
        Cochain.ofHom_comp,Cochain.comp_assoc_of_first_is_zero_cochain,mappingCone.inr_fst,
        Cochain.comp_zero,Cochain.comp_zero,smul_zero,add_zero]))

theorem retraction_cochain :
    Cochain.ofHom (retraction f) = (trace g).comp (mappingCone.fst f).1 (neg_add_cancel 1) := by
  rw [retraction,Cocycle.cochain_ofHom_homOf_eq_coe]
  rfl

theorem comparison_retraction : comparison f ≫ retraction f = 𝟙 F := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp,retraction_cochain,← Cochain.comp_assoc_of_first_is_zero_cochain,
    comparison_trace,mappingCone.inl_fst]

/-- The contracting coordinate comes from the unshifted G summand of Cone(f). -/
def correction : Cochain P G (-1) := (trace g).comp (mappingCone.snd f) (add_zero _)

theorem correction_d :
    δ (-1) 0 (correction f) = Cochain.ofHom (π g) - Cochain.ofHom (retraction f ≫ f) := by
  rw [correction,δ_comp _ _ _ 0 1 0 (neg_add_cancel _) (neg_add_cancel _) rfl,
    mappingCone.δ_snd,trace_d,Int.negOnePow_zero,one_smul,
    Cochain.ofHom_comp,Cochain.comp_assoc_of_first_is_zero_cochain,mappingCone.inr_snd,
    Cochain.comp_id,Cochain.ofHom_comp,retraction_cochain,
    Cochain.comp_assoc_of_third_is_zero_cochain,Cochain.comp_neg,add_comm,sub_eq_add_neg]

theorem correction_inr :
    (correction f).comp (Cochain.ofHom g) (add_zero _) +
      (Cochain.ofHom (retraction f)).comp (mappingCone.inl f) (zero_add _) = trace g := by
  rw [correction,retraction_cochain,add_comm,Cochain.comp_assoc_of_second_is_zero_cochain,
    Cochain.comp_assoc _ _ _ (neg_add_cancel 1) (add_neg_cancel 1) (by decide),
    ← Cochain.comp_add,mappingCone.id,Cochain.comp_id]

def contraction : Cochain P P (-1) := pair g (correction f) 0

theorem contraction_d :
    δ (-1) 0 (contraction f) + Cochain.ofHom (retraction f ≫ comparison f) =
      Cochain.ofHom (𝟙 P) := by
  apply detect g
  · rw [Cochain.add_comp,← δ_comp_ofHom,contraction,pair_π,correction_d,
      ← Cochain.ofHom_comp,← Cochain.ofHom_comp,Category.assoc,comparison_π,
      Category.id_comp,sub_add_cancel]
  have h := δ_comp (contraction f) (trace g) rfl 0 0 (-1) (by decide)
    (neg_add_cancel _) (neg_add_cancel _)
  rw [trace_d,Int.negOnePow_neg,Int.negOnePow_one,Units.neg_smul,one_smul,
    Cochain.ofHom_comp,← Cochain.comp_assoc_of_second_is_zero_cochain,
    contraction,pair_π,pair_trace,δ_zero] at h
  rw [Cochain.add_comp,Cochain.ofHom_comp,Cochain.comp_assoc_of_first_is_zero_cochain,
    comparison_trace,Cochain.id_comp,contraction]
  rw [← sub_eq_add_neg] at h
  rw [← sub_eq_zero.mp h.symm]
  exact correction_inr f

def equivalence : HomotopyEquiv F P where
  hom := comparison f
  inv := retraction f
  homotopyHomInvId := by rw [comparison_retraction]
  homotopyInvHomId := ((Cochain.equivHomotopy _ _).symm
    ⟨contraction f,(contraction_d f).symm⟩).symm

end GLCFoundations.ConeRotation
