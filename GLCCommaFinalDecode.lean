import GLCCommaFinalBridge
import GLCCommaFinalWindows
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
variable (F : C ⥤ D)
abbrev act (G : C ⥤ D) : shape C ⟶ shape D :=
  SSet.uliftFunctor.{u+1}.map (nerveMap G)

def readObj : ∀ x, old F x → C
  | high c, _ => c
  | low _, h => False.elim h

theorem read_eq (x) (a : old F x) : high (readObj F x a) = x := by
  cases x
  · exact False.elim a
  rfl

def readMap {x y} (a : old F x) (b : old F y) (f : x ⟶ y) :
    readObj F x a ⟶ readObj F y b :=
  show (high (readObj F x a) : Bridge F) ⟶ high (readObj F y b) from
    eqToHom (read_eq F x a) ≫ f ≫ eqToHom (read_eq F y b).symm

def decode (x : (reverse (shape (Bridge F))).obj t) (e : x ∈ (above (old F)).obj t) :
    (shape C).obj t := ULift.up {
  obj i := readObj F _ (e i)
  map {i j} f := readMap F (e i) (e j) (x.down.map f)
  map_id i := by
    change (eqToHom (read_eq F _ (e i)) ≫ x.down.map (𝟙 i) ≫
      eqToHom (read_eq F _ (e i)).symm) = 𝟙 _
    simp
  map_comp {i j k} f g := by
    change (eqToHom (read_eq F _ (e i)) ≫ x.down.map (f ≫ g) ≫
      eqToHom (read_eq F _ (e k)).symm) =
        (eqToHom (read_eq F _ (e i)) ≫ x.down.map f ≫ eqToHom (read_eq F _ (e j)).symm) ≫
        (eqToHom (read_eq F _ (e j)) ≫ x.down.map g ≫ eqToHom (read_eq F _ (e k)).symm)
    simp }

theorem recover (x : (reverse (shape (Bridge F))).obj t) (e : x ∈ (above (old F)).obj t) :
    (act (upper F)).app t (decode F x e) = x := by
  apply ULift.ext
  exact CategoryTheory.Functor.ext (fun i => read_eq F _ (e i)) (fun _ _ _ => rfl)

theorem back (x : (shape C).obj t) :
    decode F ((act (upper F)).app t x) (fun _ => trivial) = x := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) ?_
  intro i j f
  rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
  change (𝟙 ((upper F).obj (x.down.obj i)) ≫ (upper F).map (x.down.map f) ≫ 𝟙 _) = _
  rw [id_comp,comp_id]
  rfl

end GLCFoundations.CommaFinal
