import GLCFilteredClasses
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] [IsFiltered J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open FieldStages (model vectors basis)
open FieldStages.Weights.Telescope.Compact (push pull encode encode_push)
local notation "Q" => HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)

theorem finite_vectors (a : PerfectNerve.Good X) : Finite (vectors X) := by
  obtain ⟨fin,lo,hi,h⟩ := a
  letI := fin
  letI (i : ℤ) : Finite (FieldStages.index X i) := Module.Finite.finite_basis (basis X i)
  have bound (v : vectors X) : v.1 ∈ Finset.Icc lo hi := by
    rw [Finset.mem_Icc]
    by_contra e
    letI := PerfectNerve.small (h v.1 (by omega))
    exact (basis X _).ne_zero v.2 (Subsingleton.elim _ _)
  let f (v : vectors X) : Σ i : Finset.Icc lo hi, FieldStages.index X i.val :=
    ⟨⟨_,bound v⟩,v.2⟩
  let g (s : Σ i : Finset.Icc lo hi, FieldStages.index X i.val) : vectors X := ⟨s.1.val,s.2⟩
  have hg : Function.LeftInverse g f := fun _ => rfl
  exact Finite.of_injective f hg.injective

abbrev tuple (X Y : Ch k) := ∀ v : vectors X, Y.homology v.1

abbrev reduced (f : X ⟶ Y) : model X ⟶ model Y :=
  fieldCohomologyModelMap X ≫ f ≫ fieldCohomologyModelProjection Y

theorem component (f : X ⟶ Y) (i : ℤ) :
    (reduced f).f i = homologyMap f i := by
  change (fieldCohomologySection X i ≫ X.iCycles i) ≫ f.f i ≫
    fieldCyclesRetraction Y i ≫ Y.homologyπ i = _
  rw [assoc,← assoc (X.iCycles i),← cyclesMap_i,assoc (cyclesMap f i),
    fieldCyclesRetraction_comp_assoc,← homologyπ_naturality,← assoc,
    fieldCohomologySection_π,id_comp]

def code (f : (Q).obj X ⟶ (Q).obj Y) : tuple X Y :=
  fun v => (homologyMap (Quot.out f) v.1).hom (basis X v.1 v.2)

theorem code_map (f : X ⟶ Y) (v : vectors X) :
    code ((Q).map f) v = (homologyMap f v.1).hom (basis X v.1 v.2) := by
  have h := HomotopyCategory.homotopyOfEq (Quot.out ((Q).map f)) f
    (HomotopyCategory.quotient_map_out _)
  unfold code
  rw [h.homologyMap_eq]
  rfl

theorem code_injective (X Y : Ch k) : Function.Injective (code (X := X) (Y := Y)) := by
  intro f g e
  have t : reduced (Quot.out f) = reduced (Quot.out g) := by
    ext1 i
    rw [component,component]
    apply ModuleCat.hom_ext
    apply (basis X i).ext
    exact fun j => congrFun e ⟨i,j⟩
  let a := HomotopyCategory.isoOfHomotopyEquiv (fieldCohomologyModelHomotopyEquiv X)
  let b := HomotopyCategory.isoOfHomotopyEquiv (fieldCohomologyModelHomotopyEquiv Y)
  have h := congrArg (Q).map t
  unfold reduced at h
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,Functor.map_comp,
    HomotopyCategory.quotient_map_out,HomotopyCategory.quotient_map_out] at h
  exact (cancel_mono b.inv).mp ((cancel_epi a.hom).mp h)

def realize (y : tuple X Y) : model X ⟶ model Y where
  f i := ModuleCat.ofHom ((basis X i).constr k (fun j => y ⟨i,j⟩))
  comm' _ _ _ := (comp_zero).trans (zero_comp).symm

theorem code_surjective (X Y : Ch k) : Function.Surjective (code (X := X) (Y := Y)) := by
  intro y
  let f := fieldCohomologyModelProjection X ≫ realize y ≫ fieldCohomologyModelMap Y
  have t : reduced f = realize y := by
    unfold reduced f
    rw [← assoc,← assoc,fieldCohomologyModelMap_projection,id_comp,assoc,
      fieldCohomologyModelMap_projection,comp_id]
  refine ⟨(Q).map f,?_⟩
  funext v
  rw [code_map,← component,t]
  exact (basis X v.1).constr_basis k _ v.2

theorem code_post (f : (Q).obj A ⟶ (Q).obj X) (g : X ⟶ Y) (v : vectors A) :
    code (f ≫ (Q).map g) v = (homologyMap g v.1).hom (code f v) := by
  conv_lhs => rw [← HomotopyCategory.quotient_map_out f,← Functor.map_comp,code_map,homologyMap_comp]
  rfl

end GLCFoundations.FilteredField
