import GLCLimitColimit
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}
variable {A B U V W : Ch k} (n : ℕ)

theorem interchange (a : A ⟶ B) (b : U ⟶ V) :
    push n B b ≫ pull n a V = pull n a U ≫ push n A b := by
  unfold push pull
  simp only [← normalizedActions_mappingClass,← normalizedActions_comp,
    normalizedComp_mappingClass,id_comp,comp_id]

def sourceMap (a : A ⟶ B) : homology n B ⟶ homology n A where
  app U := pull n a U
  naturality _ _ b := interchange n a b

theorem natural (a : PerfectNerve.Good A) (b : PerfectNerve.Good B) (g : A ⟶ B) :
    colimMap (whiskerLeft (Functor.ofSequence f) (sourceMap n g)) ≫ (comparison f n a).hom =
      (comparison f n b).hom ≫ pull n g (telescope f) := by
  apply colimit.hom_ext
  intro i
  rw [ι_colimMap_assoc,on_leg,← assoc,on_leg]
  exact (interchange n g (legMap f i)).symm

/-- A finite direct sum of individual fields in arbitrary degrees
meets the source hypothesis, with repetitions allowed. -/
theorem finite_fields {I : Type u} [Finite I] (k : Type u) [Field k] (d : I → ℤ) :
    PerfectNerve.Good (∐ (fun i => fieldTerm k (d i))) := by
  letI := localization k
  let R := DerivedCategory.Q (C := Mod k)
  letI : PreservesColimitsOfShape (Discrete I) R := derivedQ_preservesCoproducts
  apply (PerfectNerve.derived _).mpr
  exact fieldFiniteCofan_perfect d (FieldStages.image R _)
    (imageColimit R (coproductIsCoproduct (fun i => fieldTerm k (d i))))

end GLCFoundations.FieldStages.Weights.Telescope.Compact
