import GLCStraightLift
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

/-- Map out of a cocone given by paths on the consecutive edges. -/
structure Tracks (D : ℕ ⥤ SSet.{u}) (X : SSet.{u}) where
  atStep : ∀ i, D.obj i ⊗ I ⟶ X
  seam : ∀ i, endpoint _ 1 ≫ atStep i = step D i ≫ endpoint _ 0 ≫ atStep (i+1)

namespace Tracks
variable (b : Tracks D X) (Y : SSet.{u})

def compare : maps X Y ⟶ families D Y :=
  pack (Z := fun i => maps (D.obj i) Y) (tower D Y)
    (fun i => vary (𝟙 _) (b.atStep i)) (fun i => by
      rw [vary_end,vary_end,b.seam,tower,Category.assoc,restrict_comp])

theorem watch_compare (i) :
    watch (b.compare Y) i = vary (𝟙 _) (b.atStep i) := watch_pack _ _ _ _

def post (g : X ⟶ P) : Tracks D P where
  atStep i := b.atStep i ≫ g
  seam i := by rw [← Category.assoc,b.seam,Category.assoc,Category.assoc]

theorem compare_post (g : X ⟶ P) :
    (b.post g).compare Y = Spaces.restrict g Y ≫ b.compare Y := by
  apply family_ext
  intro i
  rw [watch_pre,watch_compare,watch_compare,vary_pre,Category.comp_id,
    ← Category.id_comp (Spaces.restrict g Y),vary_post]
  rfl
end Tracks

def varySquare (m : P ⟶ maps X Y) (w : (Q ⊗ I) ⊗ I ⟶ X) :
    (P ⊗ I) ⊗ I ⟶ maps Q Y :=
  write ((show ((P ⊗ I) ⊗ I) ⊗ Q ⟶ P ⊗ X from
    {app := fun t x => (x.1.1.1,w.app t ((x.2,x.1.1.2),x.1.2))
     naturality := fun _ _ φ => funext fun x => Prod.ext rfl
        (congrFun (w.naturality φ) ((x.2,x.1.1.2),x.1.2))}) ≫ read m)

theorem vary_row (m : P ⟶ maps X Y) (w : (Q ⊗ I) ⊗ I ⟶ X) (j : Fin 2) :
    turn P j ≫ varySquare m w = vary m (turn Q j ≫ w) := by
  apply read_inj
  rw [read_pre,vary,varySquare,read_write,read_write]
  rfl

theorem vary_col (m : P ⟶ maps X Y) (w : (Q ⊗ I) ⊗ I ⟶ X) (j : Fin 2) :
    endpoint _ j ≫ varySquare m w = vary m (endpoint _ j ≫ w) := by
  apply read_inj
  rw [read_pre,vary,varySquare,read_write,read_write]
  rfl

namespace Replacement
variable (R : Replacement D E) (q : Cocone E) (Y : SSet.{u})

def tracks : Tracks D q.pt where
  atStep i := R.slide i ≫ q.ι.app (i+1)
  seam i := by
    rw [← Category.assoc,R.stop,← Category.assoc (endpoint _ 0),R.start]
    simp only [Category.assoc,step,q.w]

/-- The given paths become homotopic to the strict family on
the replacement, via squares lifted above the projected steps. -/
theorem compare_pull :
    Hom ((R.tracks q).compare Y ≫ pull R.p Y) (includeMap q Y) := by
  choose w a b l h using R.tile
  let m : maps q.pt Y ⟶ maps q.pt Y := 𝟙 _
  let g (i) := varySquare m (w i ≫ q.ι.app (i+1))
  have e (i) : endpoint _ 1 ≫ g i = (endpoint _ 0 ≫ g (i+1)) ≫ tower E Y i := by
    unfold g
    rw [vary_col,vary_col,← Category.assoc,h,← Category.assoc (endpoint _ 0),l,
      tower,vary_restrict]
    simp only [Category.assoc,step,q.w]
  let H := pack (Z := fun i => maps (E.obj i) Y) (tower E Y) g e
  have ew (i) : watch H i = g i := watch_pack _ _ _ _
  refine ⟨H,family_ext (fun i => ?_),family_ext (fun i => ?_)⟩
  · rw [watch_pre,ew,watch_pull,Tracks.watch_compare,vary_restrict]
    change turn _ 0 ≫ varySquare m _ = _
    rw [vary_row,← Category.assoc,a,Category.assoc]
    rfl
  rw [watch_pre,ew]
  change turn _ 1 ≫ varySquare m _ = _
  have u := watch_include (c := q) (Y := Y) (𝟙 _) i
  rw [Category.id_comp] at u
  rw [vary_row,← Category.assoc,b,Category.assoc,step,q.w,vary_constant,u]
end Replacement

end GLCFoundations.Spaces.Straight
