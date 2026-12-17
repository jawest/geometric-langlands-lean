import GLCCoproductCompactness
import Mathlib.CategoryTheory.Limits.Constructions.Filtered

/-! # Finite subcoproducts indexed directly by finite subsets -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
variable {J : Type u} {C : Type v} [Category.{w} C]

theorem filtered (J : Type u) : IsFiltered (Finset J) := by infer_instance

variable (F : J → C) [HasFiniteCoproducts C]

abbrev family (s : Finset J) (j : s) := F j.val

def diagram : Finset J ⥤ C where
  obj s := ∐ family F s
  map {s t} h := Sigma.desc (fun j : s => Sigma.ι (family F t) ⟨j.val,leOfHom h j.property⟩)

abbrev leg (s : Finset J) (j : s) : F j.val ⟶ (diagram F).obj s :=
  Sigma.ι (family F s) j

theorem transition {s t : Finset J} (h : s ⟶ t) (j : s) :
    leg F s j ≫ (diagram F).map h = leg F t ⟨j.val,leOfHom h j.property⟩ :=
  Sigma.ι_desc _ _

variable {F} (q : Cofan F)

def union : Cocone (diagram F) where
  pt := q.pt
  ι := {
    app := fun s => Sigma.desc (fun j : s => q.inj j.val)
    naturality := by
      intro s t f
      erw [Functor.const_obj_map,comp_id]
      apply Sigma.hom_ext
      intro j
      change leg F s j ≫ (diagram F).map f ≫ _ = _
      rw [← assoc,transition]
      simp only [leg,Sigma.ι_desc] }

theorem include_leg (s : Finset J) (j : s) :
    leg F s j ≫ (union q).ι.app s = q.inj j.val := Sigma.ι_desc _ _

/-- Retain the specified coordinates and send all omitted summands to zero. -/
def retract [HasZeroMorphisms C] (h : IsColimit q) (s : Finset J) :
    q.pt ⟶ (diagram F).obj s :=
  Cofan.IsColimit.desc h (fun j => if hj : j ∈ s then leg F s ⟨j,hj⟩ else 0)

theorem split [HasZeroMorphisms C] (h : IsColimit q) (s : Finset J) :
    (union q).ι.app s ≫ retract q h s = 𝟙 _ := by
  apply Sigma.hom_ext
  intro j
  change leg F s j ≫ _ = leg F s j ≫ _
  rw [← assoc,include_leg,retract,Cofan.IsColimit.fac,dif_pos j.property,comp_id]

theorem mono [HasZeroMorphisms C] (h : IsColimit q) (s : Finset J) :
    Mono ((union q).ι.app s) :=
  ⟨fun g f e => by
    have a := congrArg (fun m => m ≫ retract q h s) e
    simp only [assoc,split,comp_id] at a
    exact a⟩

end GLCFoundations.FieldStages
