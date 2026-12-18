import GLCSubstageCoverage
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}

namespace Rational
open CochainComplex
abbrev L := FieldStages.Weights.Telescope.Compact.Example.L
abbrev disk := mappingCone (𝟙 L)
abbrev scale := singleObjXSelf (ComplexShape.up ℤ) (-1) (ModuleCat.of ℚ ℚ)
abbrev h : disk.X (-2) :=
  (scale.inv ≫ (mappingCone.inl (𝟙 L)).v (-1) (-2) rfl).hom (1 : ℚ)
abbrev q : disk.X (-1) :=
  (scale.inv ≫ (mappingCone.inr (𝟙 L)).f (-1)).hom (1 : ℚ)

theorem differential : (disk.d (-2) (-1)).hom h = q := by
  change (scale.inv ≫ (mappingCone.inl (𝟙 L)).v (-1) (-2) rfl ≫ disk.d (-2) (-1)).hom
    (1 : ℚ) = _
  rw [mappingCone.inl_v_d _ (-1) (-2) 0 rfl rfl,id_f,id_comp,show L.d (-1) 0 = 0 from rfl,
    zero_comp,sub_zero]

theorem nonzero : q ≠ 0 := by
  let p := (mappingCone.snd (𝟙 L)).v (-1) (-1) (add_zero _) ≫ scale.hom
  have e : p.hom q = (1 : ℚ) := by
    change (scale.inv ≫ (mappingCone.inr (𝟙 L)).f (-1) ≫
      (mappingCone.snd (𝟙 L)).v (-1) (-1) (add_zero _) ≫ scale.hom).hom (1 : ℚ) = _
    rw [mappingCone.inr_f_snd_v_assoc,Iso.inv_hom_id]; rfl
  intro g
  rw [g,map_zero] at e
  exact zero_ne_one e

abbrev early := generated (X := disk) {⟨-1,q⟩}
abbrev later := generated (X := disk) {⟨-2,h⟩}

theorem forced (S : Stage disk) (e : h ∈ S.W (-2)) : q ∈ S.W (-1) :=
  differential ▸ S.closed (-2) (-1) h e

theorem early_bottom : early.W (-2) = ⊥ := by
  have e : entries (X := disk) {⟨-1,q⟩} (-2) = ∅ := by
    ext x
    apply iff_of_false _ (by simp)
    rintro (g|⟨v,hv,t⟩)
    · have a := Finset.mem_singleton.mp g
      exact (by decide : (-2 : ℤ) ≠ -1) (congrArg Sigma.fst a)
    obtain rfl := Finset.mem_singleton.mp hv
    exact (by decide : (-1 : ℤ)+1 ≠ -2) (congrArg Sigma.fst t)
  exact (congrArg (Submodule.span ℚ) e).trans Submodule.span_empty

theorem regression :
    h ∈ later.W (-2) ∧ q ∈ later.W (-1) ∧ q ≠ 0 ∧
    early < later ∧
    (¬ ∃ x ∈ early.W (-2), (disk.d (-2) (-1)).hom x = q) ∧
    ∃ x ∈ later.W (-2), (disk.d (-2) (-1)).hom x = q := by
  have a : h ∈ later.W (-2) := contains (Finset.mem_singleton_self _)
  have b := forced later a
  have g : ¬ ∃ x ∈ early.W (-2), (disk.d (-2) (-1)).hom x = q := by
    rintro ⟨x,hx,e⟩
    rw [early_bottom] at hx
    rw [show x = 0 by simpa using hx,map_zero] at e
    exact nonzero e.symm
  refine ⟨a,b,nonzero,lt_of_le_of_ne ?_ (fun l => g ⟨h,l.symm ▸ a,differential⟩),g,h,a,differential⟩
  apply (generated_le _ _).mpr
  intro v hv
  obtain rfl := Finset.mem_singleton.mp hv
  exact b

end Rational

end GLCFoundations.FiniteSubcomplex
