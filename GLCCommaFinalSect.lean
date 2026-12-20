import GLCCommaFinalDecode
import GLCCommaFinalFiltered
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.CommaFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly FilteredField
open CoherentNerve.Span (reverse clock turn)
open EndpointPath (I hold)
open PathExtension (endpoint)
open DirectFinal (Good contracted)
open Windows (Bounds part)
variable {J C D : Type u} [SmallCategory J] [SmallCategory C] [SmallCategory D]
  {S E : SSet.{u+1}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

open Bridge
open DirectFinal (FinalSections Rim)
open FiniteSubcomplex.Envelope

variable (F : C ⥤ D) [IsFiltered C] [F.Final]

/-- Relative lifts for every right fibration over the collage. -/
theorem sector (h : Capped.NoWeakTop C) : FinalSections (act (upper F)) := by
  intro E p hp a e
  let R := reverse (shape (Bridge F))
  let L := (⊤ : R.Subcomplex)
  let A := (⊥ : (𝟙_ SSet.{u+1}).Subcomplex)
  let w : Rim (Cones.revMap p) (above (old F)) L A := {
    val := fun {t} x _ _ i => a.app t (decode F x (i.resolve_right (fun z => z)))
    nat := by
      intro t s φ x _ _ i
      have j : x ∈ (above (old F)).obj t := i.resolve_right (fun z => z)
      exact congrFun (a.naturality (turn (Right.arr φ.unop)).op) (decode F x j)
    lies := fun {t} x _ _ i => (congrFun (NatTrans.congr_app e t) _).trans
      (recover F x (i.resolve_right (fun z => z))) }
  obtain ⟨c⟩ := IsFiltered.nonempty (C:=C)
  obtain ⟨u⟩ := CommaFinal.full (noTop F h) (high c) (old F) (stays F c)
    (left_of_before (flip hp)) w
  let m : R ⟶ reverse E := {
    app t x := u.val x trivial PUnit.unit
    naturality _ _ φ := funext fun x => u.nat φ x trivial PUnit.unit }
  let b := (Reflection.unreverse (shape (Bridge F))).inv ≫ Cones.revMap m ≫
    (Reflection.unreverse E).hom
  refine ⟨b,?_,NatTrans.ext (funext fun t => funext fun x => u.lies x trivial PUnit.unit)⟩
  apply NatTrans.ext
  funext t z
  have l : (act (upper F)).app t z ∈ (above (old F)).obj t := fun _ => trivial
  exact (u.fixed _ trivial PUnit.unit (.inl l)).trans (congrArg (a.app t) (back F z))

end GLCFoundations.CommaFinal
