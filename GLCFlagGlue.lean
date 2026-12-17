import GLCFlagStrict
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

variable (W : Tracks (stages F A) Y P)

abbrev members (s : Finset J) : FiniteSupport.atStage F A s ⊗ P ⟶ Y.val :=
  MonoidalClosed.uncurry (show P ⟶ maps (FiniteSupport.atStage F A s) Y.val from W.sample s)

theorem members_compatible (h : W.Flat) {r s : Finset J} (e : r ≤ s) :
    FiniteSupport.up F A e ▷ P ≫ members F A W s = members F A W r := by
  have l := W.compatible h (homOfLE e)
  change W.sample s ≫ (MonoidalClosed.pre (FiniteSupport.up F A e)).app Y.val = W.sample r at l
  unfold members
  rw [← MonoidalClosed.uncurry_pre_app,l]

theorem match_iff (c : Cocone (stages F A)) (w : P ⟶ sHom c.pt Y) (h : W.Flat) :
    restrictMaps c w = W ↔ ∀ s, (show (FiniteSupport.atStage F A s) ⟶ c.pt.val from c.ι.app s) ▷ P ≫
      MonoidalClosed.uncurry (show P ⟶ maps c.pt.val Y.val from w) = members F A W s := by
  constructor
  · rintro rfl s
    unfold members
    rw [sample_restrict]
    exact (MonoidalClosed.uncurry_pre_app _ _ _).symm
  intro e
  apply flat_ext (flat _ _) h
  intro s
  rw [sample_restrict]
  apply MonoidalClosed.uncurry_injective
  rw [Bridge.pre,Spaces.restrict,MonoidalClosed.uncurry_pre_app]
  exact e s

theorem adjoint_unique {U V : SSet.{u}} (B : (U ⊗ P ⟶ V) → Prop)
    (C : (P ⟶ maps U V) → Prop) (h : ∀ w, C w ↔ B (MonoidalClosed.uncurry w))
    (l : ∃! x, B x) : ∃! w, C w := by
  obtain ⟨x,hx,e⟩ := l
  refine ⟨MonoidalClosed.curry x,(h _).mpr ?_,fun y hy => ?_⟩
  · rwa [MonoidalClosed.uncurry_curry]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry]
  exact e _ ((h y).mp hy)

theorem glue (h : W.Flat) :
    ∃! w : P ⟶ sHom (union F A) Y, restrictMaps (into F A) w = W :=
  adjoint_unique (U := FiniteSupport.small F A) (V := Y.val)
    (fun g => ∀ s, FiniteSupport.enter F A s ▷ P ≫ g = members F A W s)
    (fun w => restrictMaps (into F A) (Y := Y) w = W)
    (fun w => match_iff F A W (into F A) w h)
    (FiniteSupport.compatible_family F A (members F A W) (members_compatible F A W h))

set_option maxHeartbeats 700000 in
theorem extend (a : Good A) (h : W.Flat) (Q : P.Subcomplex)
    (w : (Q : SSet) ⟶ sHom (whole F A) Y)
    (e : ∀ s, w ≫ Bridge.pre ((total F A).ι.app s) Y = Q.ι ≫ W.sample s) :
    ∃ g : P ⟶ sHom (whole F A) Y, restrictMaps (total F A) g = W ∧ Q.ι ≫ g = w := by
  letI := Y.kan
  obtain ⟨g,l,m⟩ := FiniteSupport.strict_extension F a Q (members F A W)
    (members_compatible F A W h) (MonoidalClosed.uncurry w) (by
      intro s
      rw [← MonoidalClosed.uncurry_pre_app,members,← MonoidalClosed.uncurry_natural_left]
      exact congrArg MonoidalClosed.uncurry (e s))
  refine ⟨MonoidalClosed.curry g,(match_iff F A W _ _ h).mpr ?_,?_⟩
  · rw [MonoidalClosed.uncurry_curry]
    exact l
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry]
  exact m

end GLCFoundations.Spaces.Subsets
