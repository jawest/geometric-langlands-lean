import GLCDgComplexes
import Mathlib.Data.Quot

/-!
# The ordinary category H⁰ of a dg model

Its morphisms are the closed degree-zero elements modulo degree-minus-one
boundaries. The two boundary-ideal laws are consequences of signed
Leibniz, so the quotient composition is induced by the dg composition.
-/

open CategoryTheory
open CochainComplex.HomComplex

set_option warningAsError true

universe r v u w

namespace GLCFoundations.DgModel

variable {R : Type r} [CommRing R] {X : Type u} {Y : Type w}
variable (D : DgModel.{r, v, u} R X)

/-- Closed degree-zero arrows. -/
def CyclesZero (x y : X) :=
  { f : (D.hom x y).X 0 // ((D.hom x y).d 0 1).hom f = 0 }

/-- Two closed arrows have the same class when their difference is a boundary. -/
def BoundaryRel {x y : X} (f g : D.CyclesZero x y) : Prop :=
  ∃ a : (D.hom x y).X (-1), f.val = ((D.hom x y).d (-1) 0).hom a + g.val

/-- Quotienting out boundaries is an equivalence relation. -/
def boundarySetoid (x y : X) : Setoid (D.CyclesZero x y) where
  r := D.BoundaryRel
  iseqv :=
    ⟨fun f => ⟨0, by rw [map_zero, zero_add]⟩,
      fun {f g} ⟨a, ha⟩ => ⟨-a, by rw [map_neg, ha, ← add_assoc, neg_add_cancel, zero_add]⟩,
      fun {f g h} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb, add_assoc]⟩⟩

/-- The identity is closed. -/
def cycleId (x : X) : D.CyclesZero x x := ⟨D.id x, D.id_closed x⟩

private theorem leibnizAt {x y z : X} {p q n p' q' n' : ℤ}
    (f : (D.hom x y).X p) (g : (D.hom y z).X q) (h : p + q = n)
    (hp : p + 1 = p') (hq : q + 1 = q') (hn : n + 1 = n') :
    ((D.hom x z).d n n').hom (D.comp h f g) =
      D.comp (show p + q' = n' by omega) f (((D.hom y z).d q q').hom g) +
        q.negOnePow • D.comp (show p' + q = n' by omega)
          (((D.hom x y).d p p').hom f) g := by
  subst p' q' n'
  exact D.leibniz f g h

/-- Composition of degree-zero cycles. -/
def cycleComp {x y z : X} (f : D.CyclesZero x y) (g : D.CyclesZero y z) :
    D.CyclesZero x z :=
  ⟨D.comp (zero_add 0) f.val g.val, by
    have h := D.leibnizAt (p' := 1) (q' := 1) (n' := 1) f.val g.val (zero_add 0)
      (by decide) (by decide) (by decide)
    rw [h, f.property, g.property]
    simp⟩

private theorem cycleComp_boundary_left {x y z : X} {f f' : D.CyclesZero x y}
    (g : D.CyclesZero y z) (h : D.BoundaryRel f f') :
    D.BoundaryRel (D.cycleComp f g) (D.cycleComp f' g) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨D.comp (add_zero (-1)) a g.val, ?_⟩
  change D.comp (zero_add 0) f.val g.val = _ + D.comp (zero_add 0) f'.val g.val
  have hδ := D.leibnizAt (p' := 0) (q' := 1) (n' := 0) a g.val (add_zero (-1))
    (by decide) (by decide) (by decide)
  rw [g.property] at hδ
  simp only [map_zero, zero_add, Int.negOnePow_zero, one_smul] at hδ
  rw [hδ, ha, map_add, LinearMap.add_apply]

private theorem cycleComp_boundary_right {x y z : X} (f : D.CyclesZero x y)
    {g g' : D.CyclesZero y z} (h : D.BoundaryRel g g') :
    D.BoundaryRel (D.cycleComp f g) (D.cycleComp f g') := by
  obtain ⟨b, hb⟩ := h
  refine ⟨D.comp (zero_add (-1)) f.val b, ?_⟩
  change D.comp (zero_add 0) f.val g.val = _ + D.comp (zero_add 0) f.val g'.val
  have hδ := D.leibnizAt (p' := 1) (q' := 0) (n' := 0) f.val b (zero_add (-1))
    (by decide) (by decide) (by decide)
  rw [f.property] at hδ
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero] at hδ
  rw [hδ, hb, map_add]

/-- The boundary relation is a two-sided congruence for degree-zero composition. -/
theorem cycleComp_boundary {x y z : X} {f f' : D.CyclesZero x y} {g g' : D.CyclesZero y z}
    (hf : D.BoundaryRel f f') (hg : D.BoundaryRel g g') :
    D.BoundaryRel (D.cycleComp f g) (D.cycleComp f' g') :=
  (D.boundarySetoid x z).iseqv.trans
    (D.cycleComp_boundary_left g hf) (D.cycleComp_boundary_right f' hg)

/-- The objects of H⁰ are the original objects. -/
def HZero (_ : DgModel.{r, v, u} R X) := X

/-- The map on objects to H⁰. -/
def hZeroObj (x : X) : D.HZero := x

/-- H⁰ has the standard composition of closed cochains modulo boundaries. -/
instance hZeroCategory : Category.{v} D.HZero where
  Hom x y := Quotient (D.boundarySetoid x y)
  id x := Quotient.mk _ (D.cycleId x)
  comp f g := Quotient.map₂ (fun f g => D.cycleComp f g)
    (fun {_ _} hf {_ _} hg => D.cycleComp_boundary hf hg) f g
  id_comp f := by
    refine Quotient.inductionOn f (fun f => ?_)
    exact congrArg (Quotient.mk _) (Subtype.ext (D.id_comp f.val))
  comp_id f := by
    refine Quotient.inductionOn f (fun f => ?_)
    exact congrArg (Quotient.mk _) (Subtype.ext (D.comp_id f.val))
  assoc f g h := by
    refine Quotient.inductionOn₃ f g h (fun f g h => ?_)
    exact congrArg (Quotient.mk _)
      (Subtype.ext (D.assoc f.val g.val h.val (zero_add 0) (zero_add 0) (by decide)))

/-- The class of a degree-zero cycle. -/
def hZeroClass {x y : X} (f : D.CyclesZero x y) : D.hZeroObj x ⟶ D.hZeroObj y :=
  Quotient.mk _ f

theorem hZeroClass_eq_iff {x y : X} {f g : D.CyclesZero x y} :
    D.hZeroClass f = D.hZeroClass g ↔ D.BoundaryRel f g :=
  Quotient.eq

@[simp]
theorem hZeroClass_id (x : X) : D.hZeroClass (D.cycleId x) = 𝟙 (D.hZeroObj x) := rfl

@[simp]
theorem hZeroClass_comp {x y z : X} (f : D.CyclesZero x y) (g : D.CyclesZero y z) :
    D.hZeroClass (D.cycleComp f g) = D.hZeroClass f ≫ D.hZeroClass g := rfl

namespace StrictFunctor

variable {D} {E : DgModel.{r, v, w} R Y} (P : StrictFunctor D E)

private def mapCyclesZero {x y : X} (f : D.CyclesZero x y) : E.CyclesZero (P.obj x) (P.obj y) :=
  ⟨((P.map x y).f 0).hom f.val, by
    have h := congrArg (fun g => (ModuleCat.Hom.hom g) f.val) ((P.map x y).comm 0 1)
    change ((E.hom _ _).d 0 1).hom (((P.map x y).f 0).hom f.val) =
      ((P.map x y).f 1).hom (((D.hom _ _).d 0 1).hom f.val) at h
    rw [h, f.property, map_zero]⟩

private theorem mapBoundaryRel {x y : X} {f g : D.CyclesZero x y} (h : D.BoundaryRel f g) :
    E.BoundaryRel (P.mapCyclesZero f) (P.mapCyclesZero g) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨((P.map x y).f (-1)).hom a, ?_⟩
  have hcomm := congrArg (fun g => (ModuleCat.Hom.hom g) a) ((P.map x y).comm (-1) 0)
  change ((E.hom _ _).d (-1) 0).hom (((P.map x y).f (-1)).hom a) =
    ((P.map x y).f 0).hom (((D.hom _ _).d (-1) 0).hom a) at hcomm
  change ((P.map x y).f 0).hom f.val = _ + ((P.map x y).f 0).hom g.val
  rw [hcomm, ← map_add, ha]

/-- A strict dg functor induces an ordinary functor on H⁰. -/
def hZero : D.HZero ⥤ E.HZero where
  obj x := E.hZeroObj (P.obj x)
  map f := Quotient.map (fun z => P.mapCyclesZero z) (fun _ _ h => P.mapBoundaryRel h) f
  map_id x := congrArg (Quotient.mk _) (Subtype.ext (P.map_id x))
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    exact congrArg (Quotient.mk _) (Subtype.ext (P.map_comp (zero_add 0) f.val g.val))

/-- A dg quasi-equivalence is a quasi-isomorphism on each Hom complex and
is essentially surjective on H⁰. This is not a stable nerve statement. -/
def IsQuasiEquivalence : Prop :=
  (∀ x y, QuasiIso (P.map x y)) ∧ P.hZero.EssSurj

end StrictFunctor

end GLCFoundations.DgModel

namespace GLCFoundations

section Cochains

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type r) [CommRing R] [Linear R A]

local notation "D₀" => cochainDgModel (A := A) R
local notation "KQ" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

variable {F G K : CochainComplex A ℤ}

/-- A chain map represents a closed arrow in the cochain dg model. -/
def cochainCycleOfHom (f : F ⟶ G) : (D₀).CyclesZero F G :=
  ⟨Cochain.ofHom f, by change δ 0 1 (Cochain.ofHom f) = 0; simp⟩

private def actualCycle (z : (D₀).CyclesZero F G) : Cocycle F G 0 :=
  Cocycle.mk z.val 1 (zero_add 1) z.property

/-- Read a closed degree-zero cochain as a chain map. -/
def cochainHomOfCycle (z : (D₀).CyclesZero F G) : F ⟶ G :=
  (actualCycle R z).homOf

@[simp]
theorem ofHom_cochainHomOfCycle (z : (D₀).CyclesZero F G) :
    Cochain.ofHom (cochainHomOfCycle R z) = z.val :=
  Cocycle.cochain_ofHom_homOf_eq_coe (actualCycle R z)

@[simp]
theorem cochainHomOfCycle_ofHom (f : F ⟶ G) :
    cochainHomOfCycle R (cochainCycleOfHom R f) = f :=
  Cochain.ofHom_injective (ofHom_cochainHomOfCycle R _)

private theorem cochainHomOfCycle_comp (z : (D₀).CyclesZero F G) (w : (D₀).CyclesZero G K) :
    cochainHomOfCycle R ((D₀).cycleComp z w) =
      cochainHomOfCycle R z ≫ cochainHomOfCycle R w := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp, ofHom_cochainHomOfCycle, ofHom_cochainHomOfCycle, ofHom_cochainHomOfCycle]
  rfl

/-- The boundary relation for the cochain dg model is precisely chain homotopy. -/
theorem cochainBoundaryRel_iff_homotopy (z w : (D₀).CyclesZero F G) :
    (D₀).BoundaryRel z w ↔ Nonempty (Homotopy (cochainHomOfCycle R z) (cochainHomOfCycle R w)) := by
  let e := Cochain.equivHomotopy (cochainHomOfCycle R z) (cochainHomOfCycle R w)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨e.symm ⟨a, ?_⟩⟩
    rw [ofHom_cochainHomOfCycle, ofHom_cochainHomOfCycle]
    exact ha
  · rintro ⟨h⟩
    refine ⟨(e h).val, ?_⟩
    have he := (e h).property
    exact (ofHom_cochainHomOfCycle R z).symm.trans
      (he.trans (congrArg (fun a => δ (-1) 0 (e h).val + a) (ofHom_cochainHomOfCycle R w)))

/-- Two chain maps define the same H⁰ arrow exactly when they are chain homotopic. -/
theorem cochainHZeroClass_eq_iff_homotopy (f g : F ⟶ G) :
    (D₀).hZeroClass (cochainCycleOfHom R f) = (D₀).hZeroClass (cochainCycleOfHom R g) ↔
      Nonempty (Homotopy f g) := by
  rw [DgModel.hZeroClass_eq_iff, cochainBoundaryRel_iff_homotopy,
    cochainHomOfCycle_ofHom, cochainHomOfCycle_ofHom]

/-- The comparison to Mathlib's homotopy category sends the class of a closed arrow
to the homotopy class of its chain map. -/
def cochainHZeroComparison :
    (D₀).HZero ⥤ HomotopyCategory A (ComplexShape.up ℤ) where
  obj F := (KQ).obj F
  map z := Quotient.lift (fun f => (KQ).map (cochainHomOfCycle R f))
    (fun f g h => HomotopyCategory.eq_of_homotopy _ _
      ((cochainBoundaryRel_iff_homotopy R f g).mp h).some) z
  map_id F := by
    let F' : CochainComplex A ℤ := F
    change (KQ).map (cochainHomOfCycle R ((D₀).cycleId F')) = _
    rw [show (D₀).cycleId F' = cochainCycleOfHom R (𝟙 F') from rfl,
      cochainHomOfCycle_ofHom]
    exact (KQ).map_id F'
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    change (KQ).map (cochainHomOfCycle R ((D₀).cycleComp f g)) =
      (KQ).map (cochainHomOfCycle R f) ≫ (KQ).map (cochainHomOfCycle R g)
    rw [cochainHomOfCycle_comp, Functor.map_comp]

@[simp]
theorem cochainHZeroComparison_map_ofHom (f : F ⟶ G) :
    (cochainHZeroComparison (A := A) R).map ((D₀).hZeroClass (cochainCycleOfHom R f)) = (KQ).map f :=
  congrArg ((KQ).map) (cochainHomOfCycle_ofHom R f)

instance cochainHZeroComparison_full : (cochainHZeroComparison (A := A) R).Full where
  map_surjective f := by
    refine ⟨(D₀).hZeroClass (cochainCycleOfHom R (Quot.out f)), ?_⟩
    rw [cochainHZeroComparison_map_ofHom, HomotopyCategory.quotient_map_out]

instance cochainHZeroComparison_faithful : (cochainHZeroComparison (A := A) R).Faithful where
  map_injective := by
    intro F G f g
    refine Quotient.inductionOn₂ f g (fun a b h => ?_)
    apply Quotient.sound
    apply (cochainBoundaryRel_iff_homotopy R a b).mpr
    exact ⟨HomotopyCategory.homotopyOfEq _ _ h⟩

instance cochainHZeroComparison_essSurj : (cochainHZeroComparison (A := A) R).EssSurj where
  mem_essImage X := by
    obtain ⟨F, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    exact ⟨(D₀).hZeroObj F, ⟨Iso.refl _⟩⟩

instance cochainHZeroComparison_isEquivalence :
    (cochainHZeroComparison (A := A) R).IsEquivalence where

/-- H⁰ of the actual dg model of complexes is equivalent to the homotopy category. -/
noncomputable def cochainHZeroEquivalence :
    (D₀).HZero ≌ HomotopyCategory A (ComplexShape.up ℤ) :=
  (cochainHZeroComparison (A := A) R).asEquivalence

end Cochains

section SplitFieldHZero

variable (k : Type u) [Field k]

/-- The split field inclusion is a dg quasi-equivalence: its Hom maps are even
chain isomorphisms, and the actual chain homotopy equivalences give essential
surjectivity in H⁰. -/
theorem splitFieldDgInclusion_isQuasiEquivalence :
    (splitFieldDgInclusion k).IsQuasiEquivalence := by
  constructor
  · intro V W
    letI := splitFieldDgInclusion_map_isIso k V W
    infer_instance
  · constructor
    intro K
    let K' : CochainComplex (ModuleCat.{u} k) ℤ := K
    let V (i : ℤ) := K'.homology i
    let H := cochainHZeroComparison (A := ModuleCat.{u} k) k
    exact ⟨(splitFieldDgModel k).hZeroObj V,
      ⟨H.preimageIso (splitFieldDgObjectHomotopyIso k K')⟩⟩

end SplitFieldHZero

end GLCFoundations
