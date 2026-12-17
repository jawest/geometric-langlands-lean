import GLCStageFinite

/-! # Descent from singleton stages, including after applying a functor

Only the individual coproducts used in the presentation have to be
preserved. No preservation assumption on filtered colimits is used.
-/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
variable {J : Type u} {C : Type v} [Category.{w} C]
variable {D : Type*} [Category D] {F : J → C} {q : Cofan F} (G : C ⥤ D)

def image (q : Cofan F) : Cofan (fun j => G.obj (F j)) :=
  Cofan.mk (G.obj q.pt) (fun j => G.map (q.inj j))

def imageColimit (h : IsColimit q) [PreservesColimitsOfShape (Discrete J) G] :
    IsColimit (image G q) := by
  let e : Discrete.functor F ⋙ G ≅ Discrete.functor (fun j => G.obj (F j)) :=
    Discrete.natIso (fun _ => Iso.refl _)
  refine (IsColimit.precomposeHomEquiv e _) ?_
  refine (isColimitOfPreserves G h).ofIsoColimit (Cocones.ext (Iso.refl _) ?_)
  rintro ⟨j⟩
  change G.map (q.inj j) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (q.inj j)
  rw [comp_id,id_comp]

variable [HasFiniteCoproducts C]

def component (t : Cocone (diagram F ⋙ G)) (j : J) : G.obj (F j) ⟶ t.pt :=
  G.map (leg F {j} ⟨j,Finset.mem_singleton_self _⟩) ≫ t.ι.app {j}

theorem component_at (t : Cocone (diagram F ⋙ G)) (s : Finset J) (j : s) :
    component G t j.val = G.map (leg F s j) ≫ t.ι.app s := by
  let f : ({j.val} : Finset J) ⟶ s := homOfLE (show ({j.val} : Finset J) ≤ s from
    Finset.singleton_subset_iff.mpr j.property)
  have a : G.map ((diagram F).map f) ≫ t.ι.app s = t.ι.app {j.val} := t.w f
  unfold component
  rw [← a,← assoc,← G.map_comp,transition]

variable [PreservesColimitsOfShape (Discrete J) G]
  [∀ s : Finset J, PreservesColimitsOfShape (Discrete ↥s) G]

def mappedColimit (h : IsColimit q) : IsColimit (G.mapCocone (union q)) where
  desc t := Cofan.IsColimit.desc (imageColimit G h) (component G t)
  fac t s := by
    let e := imageColimit G (coproductIsCoproduct (family F s))
    apply Cofan.IsColimit.hom_ext e
    intro j
    change G.map (leg F s j) ≫ G.map ((union q).ι.app s) ≫ _ =
      G.map (leg F s j) ≫ t.ι.app s
    rw [← assoc,← G.map_comp,include_leg]
    exact (Cofan.IsColimit.fac (imageColimit G h) (component G t) j.val).trans
      (component_at G t s j)
  uniq t m hm := by
    apply Cofan.IsColimit.hom_ext (imageColimit G h)
    intro j
    rw [Cofan.IsColimit.fac]
    change G.map (q.inj j) ≫ m = component G t j
    have a : G.map ((union q).ι.app {j}) ≫ m = t.ι.app {j} := hm _
    unfold component
    rw [← a,← assoc,← G.map_comp,include_leg]

variable (h : IsColimit q)
def unionColimit : IsColimit (union q) := mappedColimit (𝟭 C) h

end GLCFoundations.FieldStages
