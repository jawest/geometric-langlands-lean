import GLCBridgeContract
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
variable {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}
variable {b d : Data f 0}
open CoherentNerve.Span.Under (pathFiber baseMap pathMap fixed pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open PathExtension (endpoint)
open Straight (watch pack watch_pre watch_pack family_ext)
variable {P Q : SSet.{u}}

abbrev res (f : ∀ j, F j ⟶ F (j+1)) (Y : Kan.{u}) (l : ℕ) :=
  pre (f l) Y
abbrev Fam (f : ∀ j, F j ⟶ F (j+1)) (Y : Kan.{u}) :=
  Straight.space (Z := fun l => sHom (F l) Y) (res f Y)

theorem track_end (b : Data f 0) (l : ℕ) (t) :
    (track b l).app t (clock t 1) = (pre (f l) _).app t ((track b (l+1)).app t (clock t 0)) :=
  (view b).seam l (first 0) t (direct t)

def family (b : Data f 0) : 𝟙_ SSet ⟶ Fam f (apex b) :=
  pack (Z := fun l => sHom (F l) (apex b)) (res f (apex b))
    (fun l => (λ_ I).hom ≫ track b l)
    (fun l => NatTrans.ext (funext fun t => funext fun _ => track_end b l t))

abbrev target (d : Data f 0) := (family d).app (op ⦋0⦌) PUnit.unit

theorem at_target (d : Data f 0) (P : SSet.{u}) :
    Under.fixed (target d) P = ChosenFiniteProducts.toUnit P ≫ family d :=
  NatTrans.ext (funext fun t => funext fun _ =>
    (congrFun ((family d).naturality (zero t.unop.len).op) PUnit.unit).symm)

theorem watch_target (d : Data f 0) (P : SSet.{u}) (l : ℕ) (p : P.obj t) (r : I.obj t) :
    (watch (Under.fixed (target d) P) l).app t (p,r) = (track d l).app t r := by
  rw [at_target,watch_pre,family,watch_pack]
  rfl

theorem pre_post {A B : Kan.{u}} (f : A ⟶ B) (x : (sHom B X).obj t) (y : (sHom X Y).obj t) :
    (sHomComp _ _ _).app t ((pre f _).app t x,y) =
      (pre f _).app t ((sHomComp _ _ _).app t (x,y)) := by
  rw [← precomp,← precomp]
  exact congrFun (NatTrans.congr_app (e_assoc SSet A B X Y) t)
    ((eHomEquiv SSet f).app t PUnit.unit,x,y)

def image (b : Data f 0) (Y : Kan.{u}) : sHom (apex b) Y ⟶ Fam f Y :=
  pack (Z := fun l => sHom (F l) Y) (res f Y)
    (fun l => Straight.swap _ _ ≫ (track b l ▷ _) ≫ sHomComp _ _ _) (fun l => by
      apply NatTrans.ext
      funext t x
      change (sHomComp _ _ _).app t ((track b l).app t (clock t 1),x) = _
      rw [track_end,pre_post]
      rfl)

theorem watch_image (b : Data f 0) (Y : Kan.{u}) (l : ℕ) (x : (sHom (apex b) Y).obj t)
    (r : I.obj t) :
    (watch (image b Y) l).app t (x,r) = (sHomComp _ _ _).app t ((track b l).app t r,x) := by
  rw [image,watch_pack]
  rfl

abbrev Fiber (b d : Data f 0) := pathFiber (image b (apex d)) (target d)
abbrev proj (b d : Data f 0) := baseMap (image b (apex d)) (target d)
abbrev routeMap (b d : Data f 0) := pathMap (image b (apex d)) (target d)
abbrev movie (a : P ⟶ Fiber b d) := run (a ≫ routeMap b d)
abbrev screen (a : P ⟶ Fiber b d) (l : ℕ) := watch (movie a) l

theorem screen_pre (a : P ⟶ Fiber b d) (u : Q ⟶ P) (l : ℕ) :
    screen (u ≫ a) l = ((u ▷ I) ▷ I) ≫ screen a l := by
  rw [screen,movie,Category.assoc,run_pre,watch_pre]

end GLCFoundations.Spaces.Bridge
