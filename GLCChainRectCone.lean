import GLCChainRectFixed
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

open CoherentNerve.Cocones
local notation "N" => LinearPost.nerve k
variable {d : Δ[n] ⟶ LinearPost.nerve k} (c : ConeData d 0)

/-- A strict functor on the full path with its appended apex. -/
def diagram : ComposableArrows (Obj k) (0+n+1) :=
  (rectify (Cocones.read c)).choose

abbrev newBase : Δ[n] ⟶ N :=
  SSet.yonedaEquiv.symm ((N).map (front n 0).op (strict (diagram c)))

def newCone : ConeData (newBase c) 0 :=
  pack (newBase c) (strict (diagram c)) (by unfold newBase; rw [Equiv.apply_symm_apply])

theorem read_new : Cocones.read (newCone c) = strict (diagram c) := read_pack (n:=0) _ _ _

theorem compare : Run (0+n) 0 (Cocones.read (newCone c)) (Cocones.read c) := by
  rw [read_new]
  exact (rectify (Cocones.read c)).choose_spec

theorem apex_fixed : (newCone c).tip = c.tip := by
  rw [← read_tip,← read_tip]
  apply (compare c).preserves
  intro i
  right
  change n+1+i.val = 0+n+1
  have e : i.val < 1 := i.isLt
  omega

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable (A : Ch k) {D : Δ[n] ⟶ ambient k} (x : ConeData D 0)

abbrev image := (LinearPost.lift A D).app (op ⦋0⦌) x

/-- The whole linear lift is the top of this run of prisms. Its
image after forgetting is the original Kan-valued mixed simplex. -/
theorem lifted :
    let y := image A x
    let a := Cocones.read (newCone y)
    let b := Cocones.read y
    Run (0+n) 0 a b ∧ (newCone y).tip = (toModules A).app _ x.tip ∧
    (N).map (span (0+n)).op a = (N).map (span (0+n)).op b ∧
    (toKan k).app _ b = (Spaces.toSpaces A).app _ (Cocones.read x) := by
  refine ⟨compare _,apex_fixed _,(compare _).long,?_⟩
  have u : Cocones.read (image A x) = (toModules A).app _ (Cocones.read x) :=
    SSet.yonedaEquiv_comp x.cells (Spaces.applyMixed (toModules A) 0)
  exact (congrArg ((toKan k).app _) u).trans
    (congrFun (NatTrans.congr_app (forget_eq A) _) (Cocones.read x))

end GLCFoundations.ChainRect
