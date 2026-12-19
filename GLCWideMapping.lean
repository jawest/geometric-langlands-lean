import GLCWideClasses
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Wide
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open Windows (Bounds part increasing flat)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {X Y A B T : Ch k}
  {i j l : J} {K : SSet.{u+1}} {g : shape J ⟶ ambient k}

open FieldStages.Weights.Telescope.Compact (push pull push_id push_comp interchange)
open FieldStages (vectors)
variable {x : ConeData g 0}

theorem respects (n : ℕ) (A : Ch k) {a b : X ⟶ Y} (h : Homotopy a b) :
    push n A a = push n A b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (read n A Y).injective
  funext v
  rw [read_push,read_push,h.homologyMap_eq]

def system (g : shape J ⟶ ambient k) (n : ℕ) (A : Ch k) : J ⥤ FieldStages.Mod k where
  obj j := mappingHomology k n A (stage g j)
  map f := push n A (along g f)
  map_id i := by rw [unit,push_id]
  map_comp f p := (respects n A (pair g f p).some).trans (push_comp _ _ _ _).symm

def cone (x : ConeData g 0) (n : ℕ) (A : Ch k) : Cocone (system g n A) where
  pt := mappingHomology k n A (tip x)
  ι := {
    app j := push n A (inc x j)
    naturality := by
      intro i j f
      change push n A (along g f) ≫ push n A (inc x j) = push n A (inc x i) ≫ 𝟙 _
      rw [push_comp,comp_id,respects n A (relation x f).some] }

variable [IsFiltered J] {w : ConeData g 0} (hx : IsColimitVertex g w)
include hx

theorem represent (n : ℤ) (z : (tip w).homology n) :
    ∃ i, ∃ y, (homologyMap (inc w i) n).hom y = z :=
  Types.jointly_surjective_of_isColimit (erase (classes hx n)) z

theorem meet (n : ℤ) (a : (stage g i).homology n) (b : (stage g j).homology n) :
    (homologyMap (inc w i) n).hom a = (homologyMap (inc w j) n).hom b ↔
    ∃ l, ∃ (f : i ⟶ l) (p : j ⟶ l),
      (homologyMap (along g f) n).hom a = (homologyMap (along g p) n).hom b :=
  Types.FilteredColimit.isColimit_eq_iff _ (erase (classes hx n)) (i := i) (j := j)
    (xi := a) (xj := b)

theorem tuple_lift (h : PerfectNerve.Good A) (x : tuple A (tip w)) :
    ∃ j, ∃ y : tuple A (stage g j), ∀ v : vectors A, (homologyMap (inc w j) v.1).hom (y v) = x v := by
  letI := finite_vectors h
  letI := Fintype.ofFinite (vectors A)
  choose i b e using fun v : vectors A => represent hx v.1 (x v)
  obtain ⟨j,r⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let f (v : vectors A) : i v ⟶ j := (r (Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩)).some
  refine ⟨j,fun v => (homologyMap (along g (f v)) v.1).hom (b v),fun v => ?_⟩
  change (homologyMap (along g (f v)) v.1 ≫ homologyMap (inc w j) v.1).hom (b v) = _
  rw [← homologyMap_comp,← (relation w (f v)).some.homologyMap_eq]
  exact e v

theorem tuple_meet (h : PerfectNerve.Good A) {i j : J} (x : tuple A (stage g i)) (y : tuple A (stage g j))
    (e : ∀ v : vectors A, (homologyMap (inc w i) v.1).hom (x v) =
      (homologyMap (inc w j) v.1).hom (y v)) :
    ∃ l, ∃ (f : i ⟶ l) (p : j ⟶ l), ∀ v : vectors A,
      (homologyMap (along g f) v.1).hom (x v) = (homologyMap (along g p) v.1).hom (y v) := by
  letI := finite_vectors h
  letI := Fintype.ofFinite (vectors A)
  suffices ∀ s : Finset (vectors A), ∃ l, ∃ (f : i ⟶ l) (p : j ⟶ l), ∀ v ∈ s,
      (homologyMap (along g f) v.1).hom (x v) = (homologyMap (along g p) v.1).hom (y v) by
    simpa only [Finset.mem_univ,forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨l,f,p,_⟩ := IsFilteredOrEmpty.cocone_objs i j
    exact ⟨l,f,p,fun v hv => by simp at hv⟩
  | @insert v s _ ih =>
    obtain ⟨l,f,p,r⟩ := ih
    obtain ⟨m,d,q,t⟩ := (meet hx v.1 (i := i) (j := j) (x v) (y v)).mp (e v)
    obtain ⟨o,a,b,ha,hb⟩ := IsFiltered.bowtie f d p q
    refine ⟨o,f ≫ a,p ≫ a,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · rw [ha,hb,(pair g _ _).some.homologyMap_eq,(pair g _ _).some.homologyMap_eq,homologyMap_comp,homologyMap_comp,
        ModuleCat.hom_comp,ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.comp_apply,t]
    rw [(pair g _ _).some.homologyMap_eq,(pair g _ _).some.homologyMap_eq,homologyMap_comp,homologyMap_comp,
      ModuleCat.hom_comp,ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.comp_apply,r w hw]

variable (n : ℕ)

theorem mapping_lift (a : PerfectNerve.Good A) (x : mappingHomology k n A (tip w)) :
    ∃ i, ∃ y : mappingHomology k n A (stage g i), (push n A (inc w i)).hom y = x := by
  obtain ⟨i,y,h⟩ := tuple_lift hx (PerfectNerve.shifted a (n : ℤ)) (read n A _ x)
  refine ⟨i,(read n A _).symm y,(read n A _).injective ?_⟩
  funext v
  rw [read_push,Equiv.apply_symm_apply]
  exact h v

theorem mapping_meet (a : PerfectNerve.Good A) {i j : J}
    (x : mappingHomology k n A (stage g i)) (y : mappingHomology k n A (stage g j))
    (h : (push n A (inc w i)).hom x = (push n A (inc w j)).hom y) :
    ∃ l, ∃ (f : i ⟶ l) (p : j ⟶ l),
      (push n A (along g f)).hom x = (push n A (along g p)).hom y := by
  obtain ⟨l,f,p,q⟩ := tuple_meet hx (PerfectNerve.shifted a (n : ℤ)) (i := i) (j := j)
    (read n A _ x) (read n A _ y) (by intro v; rw [← read_push,← read_push,h])
  refine ⟨l,f,p,(read n A _).injective ?_⟩
  funext v
  rw [read_push,read_push,q]

def mapping_colimit (hx : IsColimitVertex g w) (n : ℕ) (a : PerfectNerve.Good A) : IsColimit (cone w n A) := by
  let G := CategoryTheory.forget (ModuleCat.{u} k)
  let R := system g n A ⋙ G
  letI : ReflectsColimit (system g n A) G := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects G
  refine Nonempty.some ((Types.isColimit_iff_bijective_desc _).mpr ⟨?_,?_⟩)
  · intro x y
    obtain ⟨i,p,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨j,q,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    obtain ⟨N,l,r,h⟩ := mapping_meet hx n a (i := i) (j := j) p q e
    have w : R.map l p = R.map r q := h
    exact (Types.Quot.map_ι (F := R) (f := l) p).symm.trans
      ((congrArg (Types.Quot.ι R N) w).trans (Types.Quot.map_ι (F := R) (f := r) q))
  intro x
  obtain ⟨i,y,h⟩ := mapping_lift hx n a x
  exact ⟨Types.Quot.ι R i y,h⟩

def comparison (hx : IsColimitVertex g w) (n : ℕ) (a : PerfectNerve.Good A) :
    colimit (system g n A) ≅ mappingHomology k n A (tip w) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (mapping_colimit hx n a)

theorem on_leg (a : PerfectNerve.Good A) (i : J) :
    colimit.ι (system g n A) i ≫ (comparison hx n a).hom = push n A (inc w i) :=
  colimit.ι_desc (cone w n A) i


end GLCFoundations.FilteredField.Wide
