import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-! Cone criterion and the split extension of the terms of a mapping cone. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open CochainComplex
variable {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ}

theorem cone_iff (f : K ⟶ L) : QuasiIso f ↔ (mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
  exact ((HomotopyCategory.subcategoryAcyclic C).mem_W_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).trans
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt _)

variable (f : K ⟶ L) (i : ℤ)
open CochainComplex.mappingCone
def coneRow : ShortComplex C :=
  ShortComplex.mk ((inr f).f i) ((fst f).1.v i (i+1) rfl) (inr_f_fst_v f _ _ rfl)

def coneSplit : (coneRow f i).Splitting where
  r := (snd f).v i i (add_zero _)
  s := (inl f).v (i+1) i (by omega)
  f_r := inr_f_snd_v f i
  s_g := inl_v_fst_v f _ _ rfl
  id := by
    apply ext_to f _ (i+1) rfl <;>
      simp [coneRow, Preadditive.add_comp, inr_f_fst_v, inr_f_snd_v, inl_v_fst_v, inl_v_snd_v]

theorem cone_zero (a : IsZero (K.X (i+1))) (b : IsZero (L.X i)) :
    IsZero ((mappingCone f).X i) := by
  rw [IsZero.iff_id_eq_zero]
  exact ext_to f i (i+1) rfl (a.eq_of_tgt _ _) (b.eq_of_tgt _ _)

theorem cone_bound (a b : ℤ) [K.IsStrictlyGE a] [L.IsStrictlyGE b] :
    IsStrictlyGE (mappingCone f) (min (a-1) b) := by
  rw [isStrictlyGE_iff]
  intro n hn
  exact cone_zero f n (K.isZero_of_isStrictlyGE a _ (by omega))
    (L.isZero_of_isStrictlyGE b _ (by omega))

end
end GLC1.ProjectiveLine.Cartier.RGamma
