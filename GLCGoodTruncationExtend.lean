import Mathlib.Algebra.Homology.Embedding.TruncGEHomology

/-! The genuine good nonnegative truncation is a natural inverse on
complexes already extended from nonnegative degrees. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace GLCGoodTruncationExtend
universe u v
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (V : Type u) [Category.{v} V] [HasZeroMorphisms V] [HasZeroObject V]
local notation "ge" => ComplexShape.embeddingUpIntGE 0

def restrictExtend (K : CochainComplex V ℕ) : ((K.extend ge).restriction ge) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i => K.extendXIso ge (i := i) rfl) (by
    intro i j _
    change (K.extendXIso ge (i := i) rfl).hom ≫ K.d i j =
      (K.extend ge).d ((ge).f i) ((ge).f j) ≫ (K.extendXIso ge (i := j) rfl).hom
    rw [extend_d_eq K ge (i := i) (j := j) rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

def restrictExtendNat :
    (ge).extendFunctor V ⋙ (ge).restrictionFunctor V ≅ 𝟭 _ :=
  NatIso.ofComponents (restrictExtend V) (by
    intro K L f
    apply HomologicalComplex.hom_ext
    intro i
    change (extendMap f ge).f ((ge).f i) ≫ (L.extendXIso ge (i := i) rfl).hom =
      (K.extendXIso ge (i := i) rfl).hom ≫ f.f i
    rw [extendMap_f f ge (i := i) rfl, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id])

variable [CategoryWithHomology V]

def goodTruncExtendNat :
    (ge).extendFunctor V ⋙ (ge).truncGE'Functor V ≅ 𝟭 _ := by
  let τ := whiskerLeft ((ge).extendFunctor V) ((ge).restrictionToTruncGE'NatTrans V)
  letI : ∀ K, IsIso (τ.app K) := fun K => by
    change IsIso ((K.extend ge).restrictionToTruncGE' ge)
    exact HomologicalComplex.Hom.isIso_of_components _
  letI : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact (asIso τ).symm ≪≫ restrictExtendNat V

/-- Good truncation preserves quasi-isomorphisms. The proof uses the
actual Mathlib comparison of cohomology above the cutoff. -/
theorem goodTrunc_preserves_quasiIso {K L : CochainComplex V ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (((ge).truncGE'Functor V).map f) := by
  apply (quasiIso_extendMap_iff _ _ (truncGE'Map f ge) ge).mp
  change QuasiIso (truncGEMap f ge)
  exact (quasiIso_truncGEMap_iff f ge).mpr (fun i i' e => by
    subst i'
    infer_instance)

end
end GLCGoodTruncationExtend
