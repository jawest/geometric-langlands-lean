import GLCMappingFiber
import GLCDgMappingShift

/-!
# Mapping into the shifted cone

A map into Cone(f)[−1] has coordinates (a,h), where a is the
projection and h is minus the second projection. Its differential
in those coordinates is (da, fa − dh).
-/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone
open ConnectiveFiber
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

abbrev obj := (mappingCone f)⟦(-1 : ℤ)⟧

def π : obj f ⟶ F where
  f i := (mappingCone.fst f).1.v (i + -1) i (by omega)
  comm' := by
    intro i j h
    change i + 1 = j at h
    change _ = ((-1 : ℤ).negOnePow • (mappingCone f).d (i + -1) (j + -1)) ≫ _
    rw [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, neg_comp,
      mappingCone.d_fst_v f _ _ _ (by omega) (by omega), neg_neg]
    suffices ∀ m : ℤ, ∀ em : m = i, (mappingCone.fst f).1.v (i + -1) i (by omega) ≫ F.d i j =
        (mappingCone.fst f).1.v (i + -1) m (by omega) ≫ F.d m j from this _ (by omega)
    rintro _ rfl
    rfl

def trace : Cochain (obj f) G (-1) :=
  Cochain.mk fun i j h => -(mappingCone.snd f).v (i + -1) j (by omega)

theorem trace_d : δ (-1) 0 (trace f) = Cochain.ofHom (π f ≫ f) := by
  apply Cochain.ext
  intro j i h
  have he : i = j := by omega
  subst he
  rw [δ_v (-1) 0 (by decide) _ i i h (i + -1) (i+1) (by omega) rfl,
    Int.negOnePow_zero,one_smul,Cochain.ofHom_v,comp_f]
  dsimp only [trace,Cochain.mk_v,π]
  change _ + ((-1 : ℤ).negOnePow • (mappingCone f).d (i + -1) (i + 1 + -1)) ≫ _ = _
  rw [Int.negOnePow_neg,Int.negOnePow_one,Units.neg_smul,one_smul,neg_comp,comp_neg,
    neg_comp,neg_neg]
  have e : ∀ m : ℤ, ∀ h : m = i,
      (mappingCone f).d (i + -1) m ≫ (mappingCone.snd f).v m i (by omega) =
      (mappingCone.fst f).1.v (i + -1) i (by omega) ≫ f.f i +
        (mappingCone.snd f).v (i + -1) (i + -1) (add_zero _) ≫ G.d (i + -1) i := by
    rintro _ rfl
    exact mappingCone.d_snd_v f _ _ (by omega)
  rw [e _ (by omega),add_comm _ (_ + _),add_neg_cancel_right]

variable (k : Type u) [Field k] [Linear k A] (K : CochainComplex A ℤ)
local notation "P" => postcompose (R := k) (F := K) f
local notation "B" => linearHomComplex k K G
local notation "Γ" => Abelian.DoldKan.Γ
local notation "N" => Abelian.DoldKan.N

/-- Shift the target Hom back before using the unshifted cone comparison. -/
def rawIso : linearHomComplex k K (obj f) ≅ raw P :=
  (linearHomTargetShiftIso k K (mappingCone f) (-1)).symm ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (linearHomTargetConeIso k K f)

private theorem fst_at (i j : ℤ) (h : i + 1 = j) (z : Cochain K (mappingCone f) i) :
    ((mappingCone.fst P).1.v i j h).hom (((linearHomTargetConeIso k K f).hom.f i).hom z) =
      z.comp (mappingCone.fst f).1 h := by
  subst j
  exact congrArg Prod.fst (linearHomTargetConeIso_apply k K f i z)

theorem raw_projection : (rawIso f k K).hom ≫ proj P = postcompose (R := k) (π f) := by
  apply (cancel_epi (linearHomTargetShiftIso k K (mappingCone f) (-1)).hom).mp
  rw [rawIso,Iso.trans_hom,Iso.symm_hom,← Category.assoc,← Category.assoc,
    Iso.hom_inv_id,Category.id_comp]
  ext1 i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ((mappingCone.fst P).1.v (i + -1) i (by omega)).hom
    (((linearHomTargetConeIso k K f).hom.f (i + -1)).hom z) =
    (Cochain.rightShift (show Cochain K (mappingCone f) (i + -1) from z) (-1) i rfl).comp
      (Cochain.ofHom (π f)) (add_zero i)
  rw [fst_at]
  apply Cochain.ext
  intro p q hpq
  have h : p + (i + -1) = q + -1 := by omega
  rw [Cochain.comp_v _ _ _ p (q + -1) q h (by omega),
    Cochain.comp_v _ _ _ p q q hpq (add_zero _),Cochain.ofHom_v,
    Cochain.rightShift_v _ _ _ _ p q hpq (q + -1) h]
  simp only [CochainComplex.shiftFunctorObjXIso,HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_inv,Category.comp_id]
  rfl

theorem raw_trace (i j : ℤ) (h : i + -1 = j) (z : Cochain K (obj f) i) :
    (hcoord P i j h).hom (((rawIso f k K).hom.f i).hom z) = z.comp (trace f) h := by
  subst j
  let e := linearHomTargetShiftIso k K (mappingCone f) (-1)
  obtain ⟨w,rfl⟩ := (HomologicalComplex.Hom.isoApp e i).toLinearEquiv.surjective z
  have r : e.hom.f i ≫ (rawIso f k K).hom.f i =
      (linearHomTargetConeIso k K f).hom.f (i + -1) := by
    rw [← comp_f,rawIso,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
    rfl
  change (hcoord P i (i + -1) rfl).hom ((e.hom.f i ≫ (rawIso f k K).hom.f i).hom w) =
    ((e.hom.f i).hom w).comp (trace f) rfl
  rw [r]
  change -(((mappingCone.snd P).v (i + -1) (i + -1) (add_zero _)).hom _) = _
  have hs := congrArg Prod.snd (linearHomTargetConeIso_apply k K f (i + -1) w)
  dsimp only at hs
  erw [hs]
  change -_ = (Cochain.rightShift (show Cochain K (mappingCone f) (i + -1) from w)
    (-1) i rfl).comp (trace f) rfl
  apply Cochain.ext
  intro p q hpq
  obtain rfl : q = p + i + -1 := by omega
  rw [Cochain.neg_v,Cochain.comp_v _ _ _ p _ _ hpq (add_zero _),
    Cochain.comp_v _ _ _ p (p + i) _ rfl rfl,
    Cochain.rightShift_v _ _ _ _ _ _ _ (p+i + -1) hpq]
  simp only [trace,Cochain.mk_v,CochainComplex.shiftFunctorObjXIso,HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_inv,Category.comp_id,comp_neg]

end GLCFoundations.FiberCone
