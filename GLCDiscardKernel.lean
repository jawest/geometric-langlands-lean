import GLCDiscardColimit
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Direct
open scoped ZeroObject
open CategoryTheory.Category
namespace Rational
abbrev shifted := Telescope.Compact.Example.L
open FiniteSupport.Rational (copies)
open HomologicalComplex CochainComplex
abbrev Label := Set ℕ

abbrev disk := mappingCone (𝟙 shifted)
abbrev collapse : Homotopy (𝟙 disk) 0 := mappingCone.homotopyToZeroOfId shifted
abbrev system := thick disk copies
abbrev q (s : Finset Label) : shifted ⟶ system.obj s :=
  mappingCone.inr (𝟙 shifted) ≫ into (sums copies) s

/-- The transient cycle has coordinate 1 in degree −1, even at stages
where its chain homotopy class is already zero. -/
def readQ (s : Finset Label) (x : shifted ⟶ system.obj s) : ℚ :=
  let c := singleObjXSelf (ComplexShape.up ℤ) (-1) (ModuleCat.of ℚ ℚ)
  (c.inv ≫ (x ≫ out (sums copies) s).f (-1) ≫
    (mappingCone.snd (𝟙 shifted)).v (-1) (-1) (add_zero _) ≫ c.hom).hom (1 : ℚ)

theorem coordinate (s : Finset Label) : readQ s (q s) = 1 := by
  unfold readQ q out into
  dsimp only
  rw [assoc,biprod.inr_snd,comp_id,← assoc ((mappingCone.inr (𝟙 shifted)).f _),
    mappingCone.inr_f_snd_v,id_comp,Iso.inv_hom_id]
  rfl

theorem q_ne (s : Finset Label) : q s ≠ 0 := by
  intro h
  have a := coordinate s
  rw [h] at a
  simp [readQ] at a

def nullQ (s : Finset Label) : Homotopy (q s) 0 := by
  simpa only [comp_id,comp_zero,zero_comp] using
    ((collapse.compLeft (mappingCone.inr (𝟙 shifted))).compRight (into (sums copies) s))

theorem kernel {s t : Finset Label} (h : s < t) :
    q s ≠ 0 ∧ Nonempty (Homotopy (q s) 0) ∧
    q s ≫ system.map (homOfLE h.le) = 0 ∧ ¬ Mono (system.map (homOfLE h.le)) := by
  have e : q s ≫ system.map (homOfLE h.le) = 0 := by
    rw [q,assoc,killed (sums copies) disk h,comp_zero]
  exact ⟨q_ne s,⟨nullQ s⟩,e,fun h' => q_ne s
    ((cancel_mono (system.map (homOfLE h.le))).mp (e.trans zero_comp.symm))⟩

theorem not_strict (s : Finset Label) :
    (¬ ∃ f, (projection (sums copies) disk).app s ≫ f = 𝟙 _) ∧
    Nonempty (Homotopy (𝟙 (system.obj s))
      ((projection (sums copies) disk).app s ≫ (sectionMap (sums copies) disk).app s)) := by
  refine ⟨?_,⟨contraction _ _ collapse _⟩⟩
  rintro ⟨f,e⟩
  apply q_ne s
  calc
    _ = q s ≫ (projection (sums copies) disk).app s ≫ f := by rw [e,comp_id]
    _ = 0 := by simp [q,into,projection]

end Rational

end GLCFoundations.FieldStages.Weights.Discard
