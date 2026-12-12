import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# The finite-support criterion for categorical compactness

For a coproduct in a preadditive category, the canonical additive map
from the direct sum of component Hom groups to the Hom group into the
coproduct is always injective. It is surjective precisely when every
morphism into the coproduct has a finite-sum expression. This criterion
is equivalent to preservation of the coproduct by additive coyoneda.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped DirectSum

set_option warningAsError true

universe v u

namespace GLCFoundations

section AddCommGrp

variable {J : Type v} [DecidableEq J]

/-- The direct sum of additive groups as a cofan. -/
noncomputable def addGroupDirectSumCofan (G : J → AddCommGrp.{v}) : Cofan G :=
  Cofan.mk (AddCommGrp.of (⨁ i, (G i : Type v))) (fun i => AddCommGrp.ofHom (DirectSum.of (fun j => (G j : Type v)) i))

/-- The direct sum cofan has the coproduct universal property. -/
noncomputable def addGroupDirectSumCofanIsColimit (G : J → AddCommGrp.{v}) :
    IsColimit (addGroupDirectSumCofan G) :=
  mkCofanColimit _
    (fun t => AddCommGrp.ofHom (DirectSum.toAddMonoid (β := fun j => (G j : Type v)) (fun i => (t.inj i).hom)))
    (fun t i => AddCommGrp.ext fun x => DirectSum.toAddMonoid_of (fun j => (t.inj j).hom) i x)
    (fun t f h => by
      apply AddCommGrp.ext
      intro x
      apply DFunLike.congr_fun (DirectSum.addHom_ext (β := fun j => (G j : Type v)) (f := f.hom) ?_) x
      intro i y
      change _ = DirectSum.toAddMonoid (fun j => (t.inj j).hom) (DirectSum.of (fun j => (G j : Type v)) i y)
      rw [DirectSum.toAddMonoid_of]
      exact congrArg (fun g : G i ⟶ t.pt => g.hom y) (h i))

private noncomputable def addGroupDirectSumComparison {G : J → AddCommGrp.{v}} (t : Cofan G) :
    (addGroupDirectSumCofan G).pt ⟶ t.pt :=
  AddCommGrp.ofHom (DirectSum.toAddMonoid (β := fun j => (G j : Type v)) (fun i => (t.inj i).hom))

private theorem addGroupDirectSumComparison_fac {G : J → AddCommGrp.{v}}
    (t : Cofan G) (i : J) :
    (addGroupDirectSumCofan G).inj i ≫ addGroupDirectSumComparison t = t.inj i :=
  AddCommGrp.ext fun x => DirectSum.toAddMonoid_of (fun j => (t.inj j).hom) i x

private theorem addGroupDirectSumComparison_bijective_iff {G : J → AddCommGrp.{v}} (t : Cofan G) :
    Function.Bijective (addGroupDirectSumComparison t).hom ↔ Nonempty (IsColimit t) := by
  constructor
  · intro h
    let e : (addGroupDirectSumCofan G).pt ≅ t.pt :=
      (AddEquiv.ofBijective (addGroupDirectSumComparison t).hom h).toAddCommGrpIso
    exact ⟨(addGroupDirectSumCofanIsColimit G).ofIsoColimit (Cocones.ext e (by
      rintro ⟨i⟩
      exact (addGroupDirectSumComparison_fac t i).trans (id_comp _).symm))⟩
  · rintro ⟨ht⟩
    let e := (addGroupDirectSumCofanIsColimit G).coconePointUniqueUpToIso ht
    have h : e.hom = addGroupDirectSumComparison t := by
      apply Cofan.IsColimit.hom_ext (addGroupDirectSumCofanIsColimit G)
      intro i
      exact ((addGroupDirectSumCofanIsColimit G).fac t ⟨i⟩).trans
        (addGroupDirectSumComparison_fac t i).symm
    rw [← h]
    exact ConcreteCategory.bijective_of_isIso e.hom

end AddCommGrp

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {J : Type v} {F : J → C} {A : C}

/-- Every arrow into a coproduct of shape `J` can be written with finite support. -/
def CoproductFiniteSupport (J : Type v) (A : C) : Prop :=
  ∀ {F : J → C} (t : Cofan F), IsColimit t → ∀ f : A ⟶ t.pt,
    ∃ s : Finset J, ∃ g : ∀ i, A ⟶ F i, f = ∑ i ∈ s, g i ≫ t.inj i

section Comparison

variable [DecidableEq J]

/-- The canonical comparison from the direct sum of Hom groups to Hom into the coproduct. -/
noncomputable def coproductHomComparison (A : C) (t : Cofan F) :
    (⨁ i, (A ⟶ F i)) →+ (A ⟶ t.pt) :=
  DirectSum.toAddMonoid (fun i => Preadditive.rightComp A (t.inj i))

@[simp]
theorem coproductHomComparison_of (t : Cofan F) (i : J) (f : A ⟶ F i) :
    coproductHomComparison A t (DirectSum.of _ i f) = f ≫ t.inj i :=
  DirectSum.toAddMonoid_of _ _ _

private noncomputable def coproductCoordinate (t : Cofan F) (ht : IsColimit t) (i : J) :
    t.pt ⟶ F i :=
  Cofan.IsColimit.desc ht (fun j => if e : j = i then eqToHom (congrArg F e) else 0)

private theorem coproductCoordinate_inj (t : Cofan F) (ht : IsColimit t) (i j : J) :
    t.inj j ≫ coproductCoordinate t ht i = if e : j = i then eqToHom (congrArg F e) else 0 :=
  Cofan.IsColimit.fac ht _ j

/-- Coproduct coordinate maps recover every entry of a finitely supported family. -/
theorem coproductHomComparison_coordinate (t : Cofan F) (ht : IsColimit t)
    (g : ⨁ i, (A ⟶ F i)) (i : J) :
    coproductHomComparison A t g ≫ coproductCoordinate t ht i = g i := by
  have h : (Preadditive.rightComp A (coproductCoordinate t ht i)).comp
      (coproductHomComparison A t) = DFinsupp.evalAddMonoidHom i := by
    apply DirectSum.addHom_ext
    intro j f
    change coproductHomComparison A t (DirectSum.of _ j f) ≫ coproductCoordinate t ht i =
      (DirectSum.of (fun l => A ⟶ F l) j f) i
    rw [coproductHomComparison_of, assoc, coproductCoordinate_inj]
    by_cases hji : j = i
    · subst j
      simp
    · rw [dif_neg hji, comp_zero, DirectSum.of_eq_of_ne _ _ _ hji]
  exact DFunLike.congr_fun h g

/-- The direct-sum comparison is injective for every coproduct in a preadditive category. -/
theorem coproductHomComparison_injective (t : Cofan F) (ht : IsColimit t) :
    Function.Injective (coproductHomComparison A t) := by
  intro g h eq
  apply DFinsupp.ext
  intro i
  rw [← coproductHomComparison_coordinate t ht g i,
    ← coproductHomComparison_coordinate t ht h i, eq]

/-- Surjectivity of the comparison is precisely the finite-sum condition. -/
theorem coproductHomComparison_surjective_iff (t : Cofan F) :
    Function.Surjective (coproductHomComparison A t) ↔
      ∀ f : A ⟶ t.pt, ∃ s : Finset J, ∃ g : ∀ i, A ⟶ F i, f = ∑ i ∈ s, g i ≫ t.inj i := by
  classical
  constructor
  · intro h f
    obtain ⟨g, rfl⟩ := h f
    refine ⟨g.support, g, ?_⟩
    conv_lhs => rw [← DirectSum.sum_support_of g]
    simp only [map_sum, coproductHomComparison_of]
  · intro h f
    obtain ⟨s, g, hg⟩ := h f
    exact ⟨∑ i ∈ s, DirectSum.of _ i (g i), by simpa only [map_sum, coproductHomComparison_of]
      using hg.symm⟩

end Comparison

private abbrev additiveHomFrom (A : C) := preadditiveCoyoneda.obj (Opposite.op A)

private noncomputable def homCofan (A : C) (t : Cofan F) :
    Cofan (fun i => (additiveHomFrom A).obj (F i)) :=
  Cofan.mk _ (fun i => (additiveHomFrom A).map (t.inj i))

private noncomputable def homCofanMappedEquiv (A : C) (t : Cofan F) :
    IsColimit ((additiveHomFrom A).mapCocone t) ≃ IsColimit (homCofan A t) := by
  let T := Discrete.functor F ⋙ additiveHomFrom A
  let S := Discrete.functor (fun i => (additiveHomFrom A).obj (F i))
  let e : T ≅ S := Discrete.natIso (fun _ => Iso.refl _)
  have b : (additiveHomFrom A).mapCocone t ≅ (Cocones.precompose e.hom).obj (homCofan A t) :=
    Cocones.ext (Iso.refl _) (by
      rintro ⟨i⟩
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ (additiveHomFrom A).map (t.inj i)
      rw [comp_id, id_comp]
      rfl)
  exact (IsColimit.equivIsoColimit b).trans (IsColimit.precomposeHomEquiv e _)

/-- For an individual coproduct, additive coyoneda preserves the cocone
exactly when all maps into its vertex have finite support. -/
theorem coproductHom_isColimit_iff_finiteSupport (t : Cofan F) (ht : IsColimit t) :
    Nonempty (IsColimit ((additiveHomFrom A).mapCocone t)) ↔
      ∀ f : A ⟶ t.pt, ∃ s : Finset J, ∃ g : ∀ i, A ⟶ F i, f = ∑ i ∈ s, g i ≫ t.inj i := by
  classical
  rw [← coproductHomComparison_surjective_iff]
  constructor
  · rintro ⟨h⟩
    have h₁ := (addGroupDirectSumComparison_bijective_iff (homCofan A t)).mpr
      ⟨(homCofanMappedEquiv A t) h⟩
    exact h₁.surjective
  · intro h
    have h₁ : Function.Bijective (addGroupDirectSumComparison (homCofan A t)).hom :=
      ⟨coproductHomComparison_injective t ht, h⟩
    obtain ⟨hs⟩ := (addGroupDirectSumComparison_bijective_iff (homCofan A t)).mp h₁
    exact ⟨(homCofanMappedEquiv A t).symm hs⟩

/-- The finite-support test for preservation of coproducts by additive coyoneda. -/
theorem coproductCompact_iff_finiteSupport (J : Type v) (A : C) [HasCoproductsOfShape J C] :
    PreservesColimitsOfShape (Discrete J) (additiveHomFrom A) ↔ CoproductFiniteSupport J A := by
  constructor
  · intro h F t ht
    letI := h
    exact (coproductHom_isColimit_iff_finiteSupport t ht).mp
      ⟨isColimitOfPreserves (additiveHomFrom A) ht⟩
  · intro h
    constructor
    intro K
    let F (i : J) := K.obj (Discrete.mk i)
    let t : Cofan F := colimit.cocone (Discrete.functor F)
    let ht : IsColimit t := colimit.isColimit _
    obtain ⟨hmap⟩ := (coproductHom_isColimit_iff_finiteSupport t ht).mpr (h t ht)
    letI : PreservesColimit (Discrete.functor F) (additiveHomFrom A) :=
      preservesColimit_of_preserves_colimit_cocone ht hmap
    let e : Discrete.functor F ≅ K := Discrete.natIso (fun i => Iso.refl (K.obj i))
    exact preservesColimit_of_iso_diagram _ e

/-- The finite-support condition passes to retracts. -/
theorem coproductFiniteSupport_of_retract {A B : C} (i : A ⟶ B) (p : B ⟶ A)
    (e : i ≫ p = 𝟙 A) (h : CoproductFiniteSupport J B) :
    CoproductFiniteSupport J A := by
  intro F t ht f
  obtain ⟨s, g, hg⟩ := h t ht (p ≫ f)
  refine ⟨s, fun j => i ≫ g j, ?_⟩
  have hh := congrArg (fun m => i ≫ m) hg
  simpa only [← assoc, e, id_comp, Preadditive.comp_sum] using hh

/-- A finite coproduct of objects satisfying the finite-support condition also
satisfies it: take the union of the supports of the restrictions to its legs. -/
theorem coproductFiniteSupport_of_finiteCofan {L : Type*} [Finite L] {U : L → C}
    (u : Cofan U) (hu : IsColimit u) (h : ∀ l, CoproductFiniteSupport J (U l)) :
    CoproductFiniteSupport J u.pt := by
  classical
  intro F t ht f
  letI := Fintype.ofFinite L
  choose s g hg using fun l => h l t ht (u.inj l ≫ f)
  let S := Finset.univ.biUnion s
  let m (j : J) : u.pt ⟶ F j :=
    Cofan.IsColimit.desc hu (fun l => if j ∈ s l then g l j else 0)
  refine ⟨S, m, ?_⟩
  apply Cofan.IsColimit.hom_ext hu
  intro l
  rw [hg l, Preadditive.comp_sum]
  have hm (j : J) : u.inj l ≫ m j = if j ∈ s l then g l j else 0 :=
    Cofan.IsColimit.fac hu _ l
  simp only [← assoc, hm]
  have hs : s l ⊆ S := Finset.subset_biUnion_of_mem s (Finset.mem_univ l)
  calc
    _ = ∑ j ∈ s l, (if j ∈ s l then g l j else 0) ≫ t.inj j :=
      Finset.sum_congr rfl (fun j hj => by simp [hj])
    _ = ∑ j ∈ S, (if j ∈ s l then g l j else 0) ≫ t.inj j :=
      Finset.sum_subset hs (fun j _ hj => by simp [hj])

/-- An arrow from a finite-support object factors through a finite subcoproduct. -/
theorem coproductFiniteSupport_factors_through_finite [HasFiniteCoproducts C]
    (t : Cofan F) (ht : IsColimit t) (h : CoproductFiniteSupport J A) (f : A ⟶ t.pt) :
    ∃ s : Finset J, ∃ q : Cofan (fun j : s => F j.1), Nonempty (IsColimit q) ∧
      ∃ i : A ⟶ q.pt, ∃ p : q.pt ⟶ t.pt, i ≫ p = f := by
  classical
  obtain ⟨s, g, hg⟩ := h t ht f
  let U (j : s) := F j.1
  let q : Cofan U := colimit.cocone (Discrete.functor U)
  let hq : IsColimit q := colimit.isColimit _
  let p : q.pt ⟶ t.pt := Cofan.IsColimit.desc hq (fun j : s => t.inj j.1)
  refine ⟨s, q, ⟨hq⟩, ∑ j : s, g j.1 ≫ q.inj j, p, ?_⟩
  rw [Preadditive.sum_comp, hg]
  have hp (j : s) : q.inj j ≫ p = t.inj j.1 := Cofan.IsColimit.fac hq _ j
  simp only [assoc, hp]
  exact Finset.sum_coe_sort s (fun j : J => g j ≫ t.inj j)

/-- If a finite-support object is the point of a coproduct, its identity
exhibits it as a retract of a finite subcoproduct. -/
theorem coproductFiniteSupport_retract_finite [HasFiniteCoproducts C]
    (t : Cofan F) (ht : IsColimit t) (h : CoproductFiniteSupport J t.pt) :
    ∃ s : Finset J, ∃ q : Cofan (fun j : s => F j.1), Nonempty (IsColimit q) ∧
      ∃ i : t.pt ⟶ q.pt, ∃ p : q.pt ⟶ t.pt, i ≫ p = 𝟙 t.pt :=
  coproductFiniteSupport_factors_through_finite t ht h (𝟙 t.pt)

end Preadditive

end GLCFoundations
