import GLCDirectLegs

/-! Contract the endpoint fiber over the actual target track. Precomposition
with the canonical coproduct cocone becomes the constant-map comparison
because every augmented stage still has its specified injection. -/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]

open Sums (atPt Cell Port onTail tail_pad bumped)
open CoherentNerve.Span (same_val direct clock stem_unique stem bit)
open EndpointPath (I)
open Telescope (start)
open Spaces.Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate frontPt zero drop single)
variable {J : Type u} {D : Finset J ⥤ Ch k} {F : J → Ch k}
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z : Ch k} {P Q : SSet.{u}}
variable {b d : Data D 0}

open scoped ZeroObject
open Sums (inj merge merge_pre)
open Spaces.Subsets.Resolution (bar Token Rel gen_surj tok_eq climb)
open Spaces (maps)
open scoped Spaces
open MonoidalClosed (curry uncurry uncurry_eq uncurry_natural_left uncurry_curry uncurry_injective)
open Spaces.Subsets.Resolution (ev_curry nat)
open FiniteSupport (inc)

variable {z : Data (sums F) 0}
open PathExtension (endpoint)
open CoherentNerve.Span.Under (pathFiber pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Spaces.Bridge (Chart)

theorem collect_high (g : P ⟶ M F Y) :
    collect (highTrack g) = g ≫ constant (B F) (M F Y) := by
  apply uncurry_injective
  rw [uncurry_eq,uncurry_eq]
  ext t ⟨x,v⟩ : 2
  obtain ⟨w,rfl⟩ := gen_surj x
  apply Sums.detect F Y
  intro a
  refine (collect_at (highTrack g) w v a).trans ?_
  change value (highTrack g) a w v = (Sums.pre (inj F a) Y).app t
    ((Spaces.eval _ (M F Y)).app t (token w,(constant _ _).app t (g.app t v)))
  rw [eval_constant,value,high_at]
  exact inc_leg F Y _ (chooseAt a w.d w.i) _

abbrev family (z : Data (sums F) 0) := collect (baseTrack z (𝟙_ SSet))
abbrev target (z : Data (sums F) 0) := (family z).app (op ⦋0⦌) PUnit.unit

theorem collect_base (z : Data (sums F) 0) (P : SSet.{u}) :
    collect (baseTrack z P) = Span.Under.fixed (target z) P := by
  have e : baseTrack z P = (baseTrack z (𝟙_ SSet)).pre (ChosenFiniteProducts.toUnit P) := rfl
  rw [e,collect_pre]
  ext t x : 2
  exact congrFun ((family z).naturality (zero t.unop.len).op) PUnit.unit

abbrev post (z : Data (sums F) 0) := constant (B F) (M F (apex z))
abbrev Fiber (z : Data (sums F) 0) := pathFiber (post z) (target z)
abbrev proj (z : Data (sums F) 0) := Span.Under.baseMap (post z) (target z)
abbrev routeMap (z : Data (sums F) 0) := pathMap (post z) (target z)
abbrev movie (a : P ⟶ Fiber z) := run (a ≫ routeMap z)

theorem movie_pre (a : P ⟶ Fiber z) (u : Q ⟶ P) :
    movie (u ≫ a) = (u ▷ I) ≫ movie a := by
  rw [movie,Category.assoc,run_pre]

theorem movie_zero (a : P ⟶ Fiber z) :
    endpoint P 0 ≫ movie a = collect (baseTrack z P) := by
  rw [collect_base,movie,run_eval,Category.assoc,routeMap,← run_eval,Spaces.Bridge.Factor.start_value]
  rfl

theorem movie_one (a : P ⟶ Fiber z) :
    endpoint P 1 ≫ movie a = collect (highTrack (a ≫ proj z)) := by
  rw [collect_high,movie,run_eval,Category.assoc,routeMap,← run_eval,Spaces.Bridge.Factor.end_value,
    Category.assoc]

theorem contracts (z : Data (sums F) 0) : Reflection.contracts (Fiber z) := by
  letI : SSet.KanComplex (M F (apex z)) := mappingModule_kan k (∐ F) (apex z)
  letI := Spaces.internal_kan (B F) (M F (apex z))
  exact Spaces.Bridge.Factor.contracts _ _ (const_equiv F _)

end GLCFoundations.FieldStages.Weights.Direct
