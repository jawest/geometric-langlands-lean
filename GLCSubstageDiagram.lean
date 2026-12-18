import GLCSubstageOrder
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}

variable (S : Stage X)

def obj : Ch k where
  X i := ModuleCat.of k (S.W i)
  d i j := ModuleCat.ofHom (((X.d i j).hom.comp (S.W i).subtype).codRestrict (S.W j)
    (fun x => S.closed i j x.val x.property))
  shape i j h := by
    ext x
    change (X.d i j).hom x.val = 0
    rw [X.shape i j h]; rfl
  d_comp_d' i j l _ _ := by
    ext x
    change (X.d i j ≫ X.d j l).hom x.val = 0
    rw [X.d_comp_d]; rfl

def inc : obj S ⟶ X where
  f i := ModuleCat.ofHom (S.W i).subtype
  comm' _ _ _ := rfl

instance inc_mono (i : ℤ) : Mono ((inc S).f i) :=
  (ModuleCat.mono_iff_injective _).mpr (S.W i).subtype_injective

instance mono : Mono (inc S) := by
  constructor
  intro Z f g h
  ext1 i
  exact (cancel_mono ((inc S).f i)).mp (congrArg (fun m => Hom.f m i) h)

def lift (f : A ⟶ X) (h : ∀ i x, (f.f i).hom x ∈ S.W i) : A ⟶ obj S where
  f i := ModuleCat.ofHom ((f.f i).hom.codRestrict _ (h i))
  comm' i j _ := by
    apply (cancel_mono ((inc S).f j)).mp
    exact f.comm i j

theorem lift_inc (f : A ⟶ X) (h) : lift S f h ≫ inc S = f := by ext1; rfl

def incl {S T : Stage X} (e : S ≤ T) : obj S ⟶ obj T :=
  lift T (inc S) fun i x => e i x.property

theorem incl_inc {S T : Stage X} (e : S ≤ T) : incl e ≫ inc T = inc S :=
  lift_inc _ _ _

variable (X)

def diagram : Stage X ⥤ Ch k where
  obj := obj
  map h := incl (leOfHom h)
  map_id i := by apply (cancel_mono (inc i)).mp; rw [incl_inc,id_comp]
  map_comp {i j l} f g := by
    apply (cancel_mono (inc l)).mp
    rw [incl_inc,assoc,incl_inc,incl_inc]

def cocone : Cocone (diagram X) where
  pt := X
  ι := {
    app := inc
    naturality := by
      intro S T f
      exact (incl_inc (leOfHom f)).trans (comp_id _).symm }

variable {X}

theorem bounded : BoundedFiniteFieldGrading (obj S).X := by
  obtain ⟨l,hl⟩ := S.support.bddBelow
  obtain ⟨r,hr⟩ := S.support.bddAbove
  refine ⟨S.finite,l,r,fun i h => ?_⟩
  have e : S.W i = ⊥ := by
    by_contra g
    exact h.elim (fun a => not_lt_of_ge (hl g) a) (fun a => not_lt_of_ge (hr g) a)
  change IsZero (ModuleCat.of k (S.W i))
  rw [e]
  exact (IsZero.iff_id_eq_zero _).mpr (by ext x)

theorem perfect : PerfectNerve.Good (obj S) := boundedFiniteFieldCohomology _ (bounded S)

end GLCFoundations.FiniteSubcomplex
