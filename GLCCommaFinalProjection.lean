import GLCCommaFinalSlide
import GLCCommaFinalSect
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 1700000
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

variable (F : C ⥤ D)

/-- The projection is stationary throughout the indexing cylinder. -/
theorem over (d : shape D ⟶ S) :
    slide F ≫ proj F ≫ d = hold _ ≫ proj F ≫ d := by
  rw [← assoc,CommaFinal.fixed,assoc]

open Cylinder (Mapped)
open Stairs (post post_covers pull_target shrink_retract initial_shrink)

variable [SSet.Quasicategory S] (d : shape D ⟶ S)

/- Apply the fixed-endpoint cylinder argument of GLCStairsTime to the
   projection. Sliding changes only the upper tag, even on mixed flags. -/
theorem drop_fiber (x y : ConeData d 0) :
    let g := proj F ≫ d
    let b := Cocones.restrict (d:=d) (proj F) rfl
    let r₀ := Cocones.restrict (d:=g) (base F) (e:=d) rfl
    let M := Mapped (b.app _ x) (b.app _ y)
    ∃ H : M ⊗ I ⟶ M, endpoint _ 0 ≫ H = 𝟙 _ ∧
      endpoint _ 1 ≫ H = post r₀ (x:=b.app _ x) (y:=b.app _ y) rfl rfl ≫
        post b (x:=x) (y:=y) rfl rfl := by
  intro g b r₀ M
  let K := shape (Bridge F)
  let m := hold K ≫ g
  let r (i : Fin 2) := Cocones.restrict (d:=m) (endpoint K i) (e:=g) rfl
  let l := Cocones.restrict (d:=g) (hold K) rfl
  let j := Cocones.restrict (d:=g) (slide F) (e:=m) (over F d)
  let u := b.app _ x
  let v := b.app _ y
  have c : Covers (r 1) := FiniteSubcomplex.Envelope.covers (Capped.endClosure K) rfl
  have k := post_covers c (l.app _ u) (l.app _ v)
  have eq (v : ConeData d 0) : j.app _ (b.app _ v) = l.app _ (b.app _ v) :=
    ConeData.ext rfl (over F v.cells)
  let a : Fin 2 → (M ⟶ Mapped (l.app _ u) (l.app _ v)) :=
    Fin.cases (post l rfl rfl) (fun _ => post j (eq x) (eq y))
  obtain ⟨H,_,q⟩ := k.cylinder (hold M) a (by intro i;fin_cases i <;> rfl)
  refine ⟨H ≫ post (r 0) rfl rfl,?_,?_⟩
  · rw [←assoc,q];rfl
  rw [←assoc,q];rfl

theorem drop_initial (x : ConeData d 0) (hx : IsColimitVertex d x) :
    IsColimitVertex (proj F ≫ d) ((Cocones.restrict (proj F) rfl).app _ x) := by
  let g := proj F ≫ d
  let b := Cocones.restrict (d:=d) (proj F) rfl
  let r₀ := Cocones.restrict (d:=g) (base F) (e:=d) rfl
  letI := under_quasi g
  apply FieldStages.Weights.Transport.initial_of_left
  intro y
  obtain ⟨z,l,t,u⟩ := Capped.compare (d:=g) (slide F) (proj F ≫ base F)
    (over F d) (start F) (finish F) rfl y
  rw [← l]
  apply pull_target (target g) (target_lifts g) z
    (show Cylinder.Witness S z.tip by rw [u];exact Capped.identity _)
  rw [t]
  obtain ⟨H,a,c⟩ := drop_fiber F d x (r₀.app _ y)
  exact shrink_retract (post r₀ rfl rfl) (post b rfl rfl) H a c (initial_shrink hx (r₀.app _ y))

variable [IsFiltered C] [F.Final]

theorem noTop_iff (h : Capped.NoWeakTop C) (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (act F ≫ d)
      ((Cocones.restrict (act F) rfl).app _ x) := by
  let y := (Cocones.restrict (d:=d) (proj F) rfl).app _ x
  have a := DirectFinal.detectSections (d:=proj F ≫ d) (sector F h) rfl y
  exact ⟨fun g => a.mp (drop_initial F d x g),fun g =>
    Capped.descend (proj F) (base F) rfl (slide F) (CommaFinal.fixed F)
      (start F) (finish F) (d:=d) (x:=y) (a.mpr g)⟩

end GLCFoundations.CommaFinal
