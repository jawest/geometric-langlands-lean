import GLCUnionFlagShrink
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
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

variable (F A)
abbrev origin := spread (into F A) (overEdge (𝟙 (union F A)))

theorem original : (canonical F A).val = origin F A := by
  change spread (into F A) (lastCone (one (union F A))) = spread (into F A) _
  apply congrArg (spread (into F A))
  apply read_inj
  refine (lastCone_read (one (union F A))).trans (Eq.trans ?_ (read_pack _ _ _).symm)
  rw [one,Equiv.apply_symm_apply]
  erw [ConeRotation.identity_edge (union F A)]
  rw [show Cocones.crush 0 0 = SimplexCategory.σ 0 by ext i : 3;exact Subsingleton.elim (α := Fin 1) _ _]
  rfl

theorem evaluated (x : (bar F A).obj t) :
    (Spaces.eval _ (FiniteSupport.small F A)).app t (x,track (origin F A) t) =
      (project F A).app t x := by
  obtain ⟨p,d,i,x,u,rfl⟩ := onto x
  unfold track row origin spread
  rw [view_build]
  refine (collect_at _ d i x u (direct t)).trans ?_
  change (Spaces.eval (FiniteSupport.atStage F A (d.obj i.down)) (FiniteSupport.small F A)).app t
    (x,(Bridge.pre ((into F A).ι.app (d.obj i.down)) (union F A)).app t
      (((singleCell (overEdge (𝟙 (union F A)))).read.run (first 0)).app t (direct t))) = _
  erw [overEdge_read,apply_pre]
  exact eval_arrow (((into F A).ι.app (d.obj i.down)) ≫ 𝟙 _) x

theorem post_eq (Y : Kan.{u}) :
    post (origin F A) Y = index F A Y.val := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq,MonoidalClosed.uncurry_eq]
  ext t ⟨x,y⟩ : 2
  refine (eval_comp (X := bar F A) (Y := FiniteSupport.small F A) (Z := Y.val)
    x (track (origin F A) t) y).trans (Eq.trans ?_ (ev_rest (project F A) x y).symm)
  rw [evaluated]

end Resolution
end GLCFoundations.Spaces.Subsets
