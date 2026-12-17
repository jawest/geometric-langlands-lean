import GLCStraightEquivalence
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}
variable {D E : ℕ ⥤ SSet.{u}} {c : Cocone D}
variable {q : Cocone E}

open FieldStages.Weights FieldStages.Weights.Telescope SimplicialModule
open FieldStages.Weights.Telescope.Compact
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
  (A : Ch k)

abbrev original := Compact.spaces f A ⋙ forgetToSSet k

abbrev unionCone :=
  (forgetToSSet k).mapCocone (colimit.cocone (Compact.spaces (Reedy.transition f) A))

theorem step_value (i : ℕ) :
    step (original f A) i = underlyingMap ((Reedy.maps A).map (f i)) := by
  unfold step original Compact.spaces
  rw [Functor.comp_map,Functor.comp_map,
    Functor.ofSequence_map_homOfLE_succ]
  rfl

def replacement : Replacement (original f A) (Reedy.diagram f A) where
  p := Reedy.augmented f A
  node i := underlyingMap ((Reedy.maps A).map (Reedy.node F i))
  section_eq i := by
    change underlyingMap ((Reedy.maps A).map (Reedy.node F i) ≫
      (Reedy.maps A).map (Reedy.proj F i)) = _
    rw [← Functor.map_comp,show Reedy.node F i ≫ Reedy.proj F i = 𝟙 _ from biprod.inr_snd,
      (Reedy.maps A).map_id]
    rfl
  slide i := Reedy.film A (Reedy.slide f i)
  start i := by
    erw [Reedy.film_end A _ 0 _ (Reedy.slide_start f i),Functor.map_comp]
    have s := step_value (Reedy.transition f) A i
    change step (Reedy.diagram f A) i = _ at s
    rw [s]
    rfl
  stop i := by
    erw [Reedy.film_end A _ 1 _ (Reedy.slide_end f i),Functor.map_comp,step_value]
    rfl
  over i := by
    change Reedy.film A (Reedy.slide f i) ≫
      underlyingMap ((Reedy.maps A).map (Reedy.proj F (i+1))) = _
    rw [Reedy.film_post,Reedy.slide_proj,Reedy.film_still,step_value]
    rfl
  lift i _ _ b _ := Reedy.lifting_property f A i b
  mono := Reedy.cofibration f A

theorem based {U V : SimplicialObject (ModuleCat.{u} k)} {a : U ⟶ V}
    (h : Reedy.BasedEquiv a) : EquivMap (underlyingMap a) := by
  obtain ⟨b,⟨p,p0,p1,_⟩,⟨q,q0,q1,_⟩⟩ := h
  exact ⟨underlyingMap b,⟨p,p0,p1⟩,q,q0,q1⟩

abbrev signed : Tracks (original f A) (sHom A (telescope f)) :=
  ((replacement f A).tracks (unionCone f A)).post (underlyingMap (Reedy.evaluate f A))

theorem signed_at (i) :
    (signed f A).atStep i = Reedy.film A (actualTrack f i) :=
  Reedy.evaluate_strict f A i

theorem signed_equiv (h : PerfectNerve.Good A) (Y : SSet.{u}) [SSet.KanComplex Y] :
    EquivMap ((signed f A).compare Y) :=
  (replacement f A).equivalence_post (erasedColimit (Reedy.transition f) A) Y
    (based (Reedy.evaluate_equiv f h))

end GLCFoundations.Spaces.Straight
