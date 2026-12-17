import GLCProjectorModel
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

theorem model_good (hx : Good X) : Good (model X) :=
  boundedFiniteFieldCohomology _ hx

theorem left (a : Homotopy (f ≫ f) f) (i : ℤ) :
    homologyMap (backTo f) i ≫ homologyMap (onto f) i = 𝟙 _ := by
  rw [← homologyMap_comp,section_eq a,homologyMap_id]

theorem right (f : X ⟶ X) (i : ℤ) :
    homologyMap (onto f) i ≫ homologyMap (backTo f) i = homologyMap f i := by
  rw [← homologyMap_comp,(round f).homologyMap_eq]

/-- The original bounds work unchanged for the retract. -/
theorem perfect (a : Homotopy (f ≫ f) f) (hx : Good X) : Good (piece f) := by
  obtain ⟨fin,lo,hi,off⟩ := hx
  refine ⟨fun i => ?_,lo,hi,fun i e => ?_⟩
  · letI := fin i
    apply FiniteDimensional.of_injective (homologyMap (backTo f) i).hom
    apply Function.LeftInverse.injective (g := (homologyMap (onto f) i).hom)
    intro x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (left a i)) x
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← left a i,(off i e).eq_of_tgt (homologyMap (backTo f) i) 0,zero_comp]

/-- The image also has zero differential, even for an unbounded X. -/
theorem flat (a : Homotopy (f ≫ f) f) : Flat (piece f) := by
  let s := canonical _ (strict_square a)
  intro i j
  have e : s.ι.f j ≫ s.π.f j = 𝟙 _ :=
    congrArg (fun g => HomologicalComplex.Hom.f g j) s.section_eq
  rw [← comp_id ((piece f).d i j),← e,← assoc,← s.ι.comm]
  change (_ ≫ 0) ≫ _ = _
  rw [comp_zero,zero_comp]

theorem nerve_split (a : Homotopy (f ≫ f) f) :
    gen (onto f) ≫ gen (backTo f) = gen f ∧ gen (backTo f) ≫ gen (onto f) = 𝟙 _ := by
  rw [← gen_comp,← gen_comp,section_eq a,gen_id]
  exact ⟨(mappingGen_eq_iff k _ _).mpr ⟨round f⟩,rfl⟩

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
