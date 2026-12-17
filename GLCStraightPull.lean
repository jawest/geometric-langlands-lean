import GLCStraightAdjust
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

def pull (p : E ⟶ D) (Y : SSet.{u}) : families D Y ⟶ families E Y :=
  pack (Z := fun i => maps (E.obj i) Y) (tower E Y)
    (fun i => watch (𝟙 (families D Y)) i ≫ Spaces.restrict (p.app i) Y) (fun i => by
      dsimp only
      rw [← Category.assoc,seam]
      simp only [leg,tower,step,Category.assoc,restrict_comp,p.naturality])

theorem watch_pull (p : E ⟶ D) (a : P ⟶ families D Y) (i) :
    watch (a ≫ pull p Y) i = watch a i ≫ Spaces.restrict (p.app i) Y := by
  rw [watch_pre,pull,watch_pack,← Category.assoc,← watch_pre,Category.comp_id]

theorem leg_pull (p : E ⟶ D) (a : P ⟶ families D Y) (i) :
    leg (a ≫ pull p Y) i = leg a i ≫ Spaces.restrict (p.app i) Y := by
  rw [leg,watch_pull,leg,Category.assoc]

theorem leg_pre (a : P ⟶ space r) (u : Q ⟶ P) (i) :
    leg (u ≫ a) i = u ≫ leg a i := by
  rw [leg,watch_pre,leg]
  rfl

/-- A path of source maps acting on a variable family of test maps. -/
def vary (m : P ⟶ maps X Y) (u : Q ⊗ I ⟶ X) : P ⊗ I ⟶ maps Q Y :=
  write ((show (P ⊗ I) ⊗ Q ⟶ P ⊗ X from
    {app := fun t x => (x.1.1,u.app t (x.2,x.1.2))
     naturality := fun _ _ φ => funext fun x => Prod.ext rfl
        (congrFun (u.naturality φ) (x.2,x.1.2))}) ≫ read m)

theorem vary_end (m : P ⟶ maps X Y) (u : Q ⊗ I ⟶ X) (j : Fin 2) :
    endpoint _ j ≫ vary m u = m ≫ Spaces.restrict (endpoint _ j ≫ u) Y := by
  apply read_inj
  rw [read_pre,read_restrict,vary,read_write]
  rfl

theorem vary_pre (m : P ⟶ maps X Y) (u : Q ⊗ I ⟶ X) {L : SSet.{u}} (v : L ⟶ P) :
    v ▷ I ≫ vary m u = vary (v ≫ m) u := by
  apply read_inj
  rw [read_pre,vary,vary,read_write,read_write,read_pre]
  rfl

theorem vary_restrict (m : P ⟶ maps X Y) (u : Q ⊗ I ⟶ X) {L : SSet.{u}} (v : L ⟶ Q) :
    vary m u ≫ Spaces.restrict v Y = vary m (v ▷ I ≫ u) := by
  apply read_inj
  rw [read_restrict,vary,vary,read_write,read_write]
  rfl

theorem vary_post (m : P ⟶ maps X Y) (u : Q ⟶ X) {L : SSet.{u}} (v : L ⊗ I ⟶ Q) :
    vary (m ≫ Spaces.restrict u Y) v =
      vary m (v ≫ u) := by
  apply read_inj
  rw [vary,vary,read_write,read_write,read_restrict]
  rfl

theorem vary_constant (m : P ⟶ maps X Y) (u : Q ⟶ X) :
    vary m (fst _ ≫ u) = fst _ ≫ m ≫ Spaces.restrict u Y := by
  apply read_inj
  rw [vary,read_write,read_pre,read_restrict]
  rfl

end GLCFoundations.Spaces.Straight
