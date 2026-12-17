import GLCFlagLast
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

open FieldStages (leg)
open PerfectNerve (Good)
variable {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)

abbrev StrictCone := (strictPart F A).toSSet

variable (b z : (StrictCone F A) _⦋0⦌)

def forget : Right.space b z ⟶ Maps b.val z.val :=
  Reflection.onRight (strictPart F A).ι rfl rfl

def allFlags : Right.space b z ⟶ Flags b.val z.val :=
  forget F A b z ≫ (comparison b.val z.val).hom

theorem strict_injective (t : SimplexCategoryᵒᵖ) :
    Function.Injective ((allFlags F A b z).app t) := by
  intro x y h
  have e := congrArg ((comparison b.val z.val).inv.app t) h
  change (((forget F A b z ≫ (comparison b.val z.val).hom) ≫ (comparison b.val z.val).inv).app t x) =
    (((forget F A b z ≫ (comparison b.val z.val).hom) ≫ (comparison b.val z.val).inv).app t y) at e
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id] at e
  have m := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext m)

theorem image_flags (w : (Flags b.val z.val) _⦋n⦌) :
    (∃ x, (allFlags F A b z).app _ x = w) ↔
      (w.val.2.atVertex (endPt n)).Flat := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.val.property _
  intro h
  have left : Flat (restrictEntry (Right.initial n) w.val).2 := by
    have e : restrictEntry (Right.initial n) w.val = restrictEntry (down n) (encode b.val) :=
      w.property.1
    rw [e]
    exact reindex_flat _ _ b.property
  have both : Flat w.val.2 := by
    intro i
    obtain ⟨i,rfl⟩|rfl := casesPt i
    · exact old_flat _ left i
    exact h
  let y := (comparison b.val z.val).inv.app _ w
  have e : encode y.val = w.val :=
    congrArg Subtype.val (congrFun (NatTrans.congr_app (comparison b.val z.val).inv_hom_id _) w)
  have l : Flat (view y.val) := by
    change Flat (encode y.val).2
    rw [e]
    exact both
  exact ⟨⟨⟨y.val,l⟩,Subtype.ext y.property.1,Subtype.ext y.property.2⟩,Subtype.ext e⟩

theorem union_criterion :
    IsColimitVertex (diagram (stages F A)) (canonical F A).val ↔
      ∀ z : Data (stages F A) 0, Reflection.contracts (Flags (canonical F A).val z) := by
  letI := Spaces.quasicategory.{u}
  constructor
  · exact fun h z => Reflection.contracts_of_iso (comparison _ z).symm (h.2 z)
  exact fun h => ⟨Assembly.under_quasi _,fun z => Reflection.contracts_of_iso (comparison _ z) (h z)⟩

theorem full_of_flags (a : Good A)
    (h : ∀ z : Data (stages F A) 0, Reflection.contracts (Flags (canonical F A).val z)) :
    IsColimitVertex (FiniteSupport.imageDiagram F A) (FiniteSupport.imageCone F A) :=
  full_of_union F A a ((union_criterion F A).mpr h)

end GLCFoundations.Spaces.Subsets
