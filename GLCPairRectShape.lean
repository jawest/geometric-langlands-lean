import GLCChainRectTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open WalkingParallelPair

abbrev K := SSet.uliftFunctor.{u}.obj (CategoryTheory.nerve WalkingParallelPair)
abbrev branch (b : Bool) : zero ⟶ one :=
  if b then WalkingParallelPairHom.right else WalkingParallelPairHom.left

abbrev generator (b : Bool) : K.{u} _⦋1⦌ := ULift.up (ComposableArrows.mk₁ (branch b))
abbrev leg (b : Bool) : Δ[1] ⟶ K.{u} := yonedaEquiv.symm (generator b)

def index : WalkingParallelPair ⥤ Fin 2 :=
  parallelPair (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (homOfLE (by decide))

def word (x : K.{u}.obj t) : (Δ[1] : SSet.{u}).obj t :=
  stdSimplex.objMk ⟨fun i => index.obj (x.down.obj i),
    fun _ _ h => leOfHom (index.map (x.down.map (homOfLE h)))⟩

def label : ∀ {a b : WalkingParallelPair}, WalkingParallelPairHom a b → Bool
  | _,_, .left => false
  | _,_, .right => true
  | _,_, .id _ => false

abbrev tag (x : K.obj t) := label x.down.hom

theorem obj_back (b : Bool) (i : WalkingParallelPair) :
    (ComposableArrows.mk₁ (branch b)).obj (index.obj i) = i := by cases i <;> rfl

theorem subinterval {a b c d : WalkingParallelPair}
    (f : WalkingParallelPairHom a b) (g : WalkingParallelPairHom b c)
    (h : WalkingParallelPairHom c d) :
    let z := label (WalkingParallelPairHom.comp f (WalkingParallelPairHom.comp g h))
    (ComposableArrows.mk₁ (branch z)).map (index.map g) =
      eqToHom (obj_back z b) ≫ (g : b ⟶ c) ≫ eqToHom (obj_back z c).symm := by
  cases f <;> cases g <;> cases h <;> first | rfl | (cases a <;> rfl)

/-- Every simplex, including every degeneracy, comes from one branch. -/
theorem cover (x : K.{u}.obj t) : (leg (tag x)).app t (word x) = x := by
  apply ULift.ext
  apply ComposableArrows.ext (fun i => obj_back (tag x) (x.down.obj i))
  intro i hi
  have e : tag x = label (x.down.map' 0 i ≫ x.down.map' i (i+1) ≫
      x.down.map' (i+1) t.unop.len) := by
    unfold tag ComposableArrows.hom
    rw [x.down.map'_comp 0 i t.unop.len, x.down.map'_comp i (i+1) t.unop.len]
  change (ComposableArrows.mk₁ (branch (tag x))).map (index.map (x.down.map' i (i+1))) =
    eqToHom (obj_back (tag x) _) ≫ x.down.map' i (i+1) ≫ eqToHom (obj_back (tag x) _).symm
  rw [e]
  exact subinterval _ _ _

theorem read_word (b : Bool) (x : (Δ[1] : SSet.{u}).obj t) :
    word ((leg b).app t x) = x := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change index.obj ((ComposableArrows.mk₁ (branch b)).obj (x.down.toOrderHom i)) =
    x.down.toOrderHom i
  generalize x.down.toOrderHom i = j
  fin_cases j <;> rfl

end GLCFoundations.PairRect
