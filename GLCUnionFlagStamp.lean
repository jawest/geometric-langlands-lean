import GLCUnionFlagInitial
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

variable (l : J)
def testAt {p : ℕ} (d : Word J p) : ⦋p⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if l ∈ d.obj i then 1 else 0,by
    intro i j h
    dsimp only
    split
    next e =>
      have m : d.obj i ≤ d.obj j := leOfHom (d.map (homOfLE h))
      rw [if_pos (m e)]
    exact Fin.zero_le _⟩

def label (z : Token F A t) : I.obj t := ULift.up (Right.cut z.u ≫ testAt l z.d)

theorem label_eq {x y : Token F A t} (h : Rel x y) : label l x = label l y := by
  cases h with
  | pre d a u x h =>
    dsimp only [label]
    rw [Right.cut_join]
  | change d θ i u x h =>
    dsimp only [label,send]
    rw [Right.cut_push]
    rfl

def stamp (F : J → Ch k) (A : Ch k) : bar F A ⟶ I where
  app _ := Quot.lift (label l) (fun _ _ => label_eq l)
  naturality := by
    intro t r f
    funext x
    obtain ⟨z,rfl⟩ := gen_surj x
    rfl

variable (g : bar F A ⟶ Y.val)
def markRows : Corners F A (Right.point Y) := fun _ =>
  MonoidalClosed.curry (ChosenFiniteProducts.fst _ _ ≫ g)

theorem marked : Law (markRows (Y := Y) g) := by
  intro i j t y c
  have e (v : V.{u} 0) : v = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  obtain rfl := e i
  obtain rfl := e j
  rw [single (Right.join y (upPath c)),single y]
  exact (right_id _).symm

def flagTarget : Data (stages F A) 0 :=
  Subsets.build (unfoldRows _ (marked (Y := Y) g))

theorem flagValue (x : (bar F A).obj t) :
    (Spaces.eval _ Y.val).app t (x,track (flagTarget (Y := Y) g) t) = g.app t x := by
  unfold track row flagTarget
  rw [view_build]
  have e : rows (unfoldRows _ (marked (Y := Y) g)) = markRows (Y := Y) g := by
    funext i
    exact represent.apply_symm_apply _
  rw [e]
  exact ev_curry (ChosenFiniteProducts.fst _ _ ≫ g) x (direct t)

end Resolution
end GLCFoundations.Spaces.Subsets
