import GLCProjectorPerfect
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y : Ch k} {f : X ⟶ X}

abbrev quotient (k : Type u) [Field k] := HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)

theorem quotient_split (a : Homotopy (f ≫ f) f) :
    (quotient k).map (onto f) ≫ (quotient k).map (backTo f) = (quotient k).map f ∧
    (quotient k).map (backTo f) ≫ (quotient k).map (onto f) = 𝟙 _ := by
  unfold quotient
  rw [← Functor.map_comp,← Functor.map_comp,section_eq a,CategoryTheory.Functor.map_id]
  exact ⟨HomotopyCategory.eq_of_homotopy _ _ (round f),rfl⟩

abbrev HC (k : Type u) [Field k] := HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)

variable {A : HC k} {b : A ⟶ A}

def witness (h : b ≫ b = b) : Homotopy (b.out ≫ b.out) b.out :=
  HomotopyCategory.homotopyOfEq _ _ (by
    rw [Functor.map_comp,HomotopyCategory.quotient_map_out,h])

/-- The native ordinary categorical property, without boundedness. -/
theorem ordinary (k : Type u) [Field k] : IsIdempotentComplete (HC k) where
  idempotents_split A b h := by
    obtain ⟨r,l⟩ := quotient_split (witness h)
    exact ⟨_,_,_,l,r.trans (HomotopyCategory.quotient_map_out b)⟩

theorem perfect_split (h : b ≫ b = b) (a : Good A.as) :
    ∃ (B : HC k) (i : B ⟶ A) (r : A ⟶ B), Good B.as ∧ i ≫ r = 𝟙 _ ∧ r ≫ i = b := by
  obtain ⟨r,l⟩ := quotient_split (witness h)
  exact ⟨_,_,_,perfect (witness h) a,l,r.trans (HomotopyCategory.quotient_map_out b)⟩

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
