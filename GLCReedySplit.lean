import GLCReedyFill
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject

open CategoryTheory.Abelian.DoldKan (N Γ)
open MonoidalCategory PathExtension
open Cocones.Assembly
variable {k : Type u} [Field k] {X Y Z : SimplicialObject (Mod k)} {n : ℕ}

namespace Split
variable {B C : ChainComplex (Mod k) ℕ}
def rep (B : ChainComplex (Mod k) ℕ) (i : ℕ) : B.homology i ⟶ B.cycles i := by
  letI := ModuleCat.projective_of_free (Basis.ofVectorSpace k (B.homology i))
  exact Projective.factorThru (𝟙 _) (B.homologyπ i)

theorem rep_π (B : ChainComplex (Mod k) ℕ) (i : ℕ) :
    rep B i ≫ B.homologyπ i = 𝟙 _ := by
  letI := ModuleCat.projective_of_free (Basis.ofVectorSpace k (B.homology i))
  exact Projective.factorThru_comp _ _

theorem retract (B : ChainComplex (Mod k) ℕ) (i : ℕ) :
    ∃ r : B.X i ⟶ B.cycles i, B.iCycles i ≫ r = 𝟙 _ := by
  have hi := (ModuleCat.mono_iff_injective (B.iCycles i)).mp inferInstance
  obtain ⟨r, hr⟩ := (B.iCycles i).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩

def realize (a : ∀ i, B.homology i ⟶ C.homology i) : B ⟶ C where
  f i := (retract B i).choose ≫ B.homologyπ i ≫ a i ≫ rep C i ≫ C.iCycles i
  comm' i j _ := by
    simp only [assoc,iCycles_d,comp_zero]
    rw [← toCycles_i B i j,assoc,← assoc (B.iCycles j),(retract B j).choose_spec,id_comp,
      ← assoc,toCycles_comp_homologyπ,zero_comp]

theorem value (a : ∀ i, B.homology i ⟶ C.homology i) (i) :
    homologyMap (realize a) i = a i := by
  have h : cyclesMap (realize a) i = B.homologyπ i ≫ a i ≫ rep C i := by
    apply (cancel_mono (C.iCycles i)).mp
    rw [cyclesMap_i]
    change B.iCycles i ≫ (retract B i).choose ≫ _ = _
    rw [← assoc,(retract B i).choose_spec,id_comp,assoc,assoc]
  apply (cancel_epi (B.homologyπ i)).mp
  rw [homologyπ_naturality,h,assoc,assoc,rep_π,comp_id]

theorem absorb (g : B ⟶ C) (a : ∀ i, C.homology i ⟶ B.homology i)
    (h : ∀ i, a i ≫ homologyMap g i = 𝟙 _) :
    realize a ≫ g ≫ realize a = realize a := by
  ext i : 1
  rw [comp_f,comp_f]
  dsimp only [realize]
  simp only [assoc]
  rw [← cyclesMap_i_assoc,← assoc (C.iCycles i),(retract C i).choose_spec,id_comp,
    ← assoc (cyclesMap g i),← homologyπ_naturality,assoc (B.homologyπ i),
    ← assoc (rep B i),rep_π,id_comp,← assoc (a i),h,id_comp]
end Split

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
