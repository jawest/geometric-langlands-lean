import GLCFilteredBasis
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

variable (D)
theorem tuple_lift (h : PerfectNerve.Good A) (x : tuple A (point D)) :
    ∃ j, ∃ y : tuple A (D.obj j), ∀ v : vectors A, (homologyMap (leg D j) v.1).hom (y v) = x v := by
  letI := finite_vectors h
  letI := Fintype.ofFinite (vectors A)
  choose i b e using fun v : vectors A => represent D v.1 (x v)
  obtain ⟨j,r⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let f (v : vectors A) : i v ⟶ j := (r (Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩)).some
  refine ⟨j,fun v => (homologyMap (D.map (f v)) v.1).hom (b v),fun v => ?_⟩
  change (homologyMap (D.map (f v)) v.1 ≫ homologyMap (colimit.ι D j) v.1).hom (b v) = _
  rw [← homologyMap_comp,colimit.w]
  exact e v

theorem tuple_meet (h : PerfectNerve.Good A) {i j : J} (x : tuple A (D.obj i)) (y : tuple A (D.obj j))
    (e : ∀ v : vectors A, (homologyMap (leg D i) v.1).hom (x v) =
      (homologyMap (leg D j) v.1).hom (y v)) :
    ∃ l, ∃ (f : i ⟶ l) (g : j ⟶ l), ∀ v : vectors A,
      (homologyMap (D.map f) v.1).hom (x v) = (homologyMap (D.map g) v.1).hom (y v) := by
  letI := finite_vectors h
  letI := Fintype.ofFinite (vectors A)
  suffices ∀ s : Finset (vectors A), ∃ l, ∃ (f : i ⟶ l) (g : j ⟶ l), ∀ v ∈ s,
      (homologyMap (D.map f) v.1).hom (x v) = (homologyMap (D.map g) v.1).hom (y v) by
    simpa only [Finset.mem_univ,forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨l,f,g,_⟩ := IsFilteredOrEmpty.cocone_objs i j
    exact ⟨l,f,g,fun v hv => by simp at hv⟩
  | @insert v s _ ih =>
    obtain ⟨l,f,g,r⟩ := ih
    obtain ⟨m,p,q,t⟩ := (meet D v.1 (i := i) (j := j) (x v) (y v)).mp (e v)
    obtain ⟨o,a,b,ha,hb⟩ := IsFiltered.bowtie f p g q
    refine ⟨o,f ≫ a,g ≫ a,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · rw [ha,hb,Functor.map_comp,Functor.map_comp,homologyMap_comp,homologyMap_comp,
        ModuleCat.hom_comp,ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.comp_apply,t]
    rw [Functor.map_comp,Functor.map_comp,homologyMap_comp,homologyMap_comp,
      ModuleCat.hom_comp,ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.comp_apply,r w hw]

def read (n : ℕ) (A X : Ch k) :
    mappingHomology k n A X ≃ tuple (A⟦(n : ℤ)⟧) X :=
  (encode n A X).trans (((Iso.homCongr (((Q).commShiftIso (n : ℤ)).app A).symm (Iso.refl _))).trans
    (Equiv.ofBijective _ ⟨code_injective _ _,code_surjective _ _⟩))

theorem read_eq (n : ℕ) (x : mappingHomology k n A X) :
    read n A X x = code ((((Q).commShiftIso (n : ℤ)).app A).hom ≫ encode n A X x) := by
  change code (_ ≫ encode n A X x ≫ 𝟙 _) = _
  rw [comp_id]
  rfl

theorem read_push (n : ℕ) (f : X ⟶ Y) (x : mappingHomology k n A X) (v : vectors (A⟦(n : ℤ)⟧)) :
    read n A Y ((push n A f).hom x) v =
      (homologyMap f v.1).hom (read n A X x v) := by
  rw [read_eq,read_eq,encode_push,← assoc,code_post]

end GLCFoundations.FilteredField
