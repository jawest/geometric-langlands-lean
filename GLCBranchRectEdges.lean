import GLCBranchRectGlue
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.BranchRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {J : Type}
open WalkingParallelFamily (one zero)

open PairRect (atTime)

def pin (a : S _⦋0⦌) : Δ[1] ⟶ S :=
  stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ yonedaEquiv.symm a

theorem pin_eval (a : S _⦋0⦌) (y : (Δ[1] : SSet.{u}).obj t) :
    (pin a).app t y = S.map (SimplexCategory.const t.unop ⦋0⦌ 0).op a := by
  change S.map (y.down ≫ SimplexCategory.σ (0 : Fin 1)).op a = _
  rw [show y.down ≫ SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const t.unop ⦋0⦌ 0 from by
    ext i : 3; exact @Subsingleton.elim (Fin 1) _ _ _]

theorem assemble_edges (l r : S _⦋0⦌) (f : J → S _⦋1⦌) (e : ∀ i, S.δ 0 (f i) = r)
    (v : ∀ i, S.δ 1 (f i) = l) :
    ∃ d : K J ⟶ S, d.app (op ⦋0⦌) (node zero _) = l ∧
      d.app (op ⦋0⦌) (node one _) = r ∧ ∀ i, d.app _ (generator i) = f i := by
  let w (a : WalkingParallelFamily J) : S _⦋0⦌ := WalkingParallelFamily.casesOn a l r
  let u (a : WalkingParallelFamily J) := pin (w a)
  let p (i : J) := forgetTime ≫ yonedaEquiv.symm (f i)
  have h : Compatible u p := by
    intro i j t y
    let b : Fin 2 := if j = 0 then 1 else 0
    have q : S.δ b (f i) = w (endpt j) := by
      fin_cases j
      · exact v i
      exact e i
    change S.map (SimplexCategory.const t.unop ⦋1⦌ j).op (f i) = (pin (w (endpt j))).app t y
    rw [pin_eval,← q,show SimplexCategory.const t.unop ⦋1⦌ j =
      SimplexCategory.const t.unop ⦋0⦌ 0 ≫ SimplexCategory.δ b from by
        ext x : 3; fin_cases j <;> rfl,op_comp,FunctorToTypes.map_comp_apply]
    rfl
  let d := atTime _ 0 ≫ paste u p h
  have m (a : WalkingParallelFamily J) : d.app (op ⦋0⦌) (node a _) = w a := by
    change (pin (w a)).app _ (stdSimplex.const 1 0 (op ⦋0⦌)) = _
    rw [pin_eval,show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i : 3;fin_cases i;rfl,
      op_id,FunctorToTypes.map_id_apply]
  refine ⟨d,m zero,m one,fun i => ?_⟩
  let x : (Δ[1] : SSet.{u}) _⦋1⦌ := ULift.up (𝟙 ⦋1⦌)
  have a : (leg i).app _ x = generator i :=
    (SSet.yonedaEquiv (X:=K.{u} J) (n:=⦋1⦌)).apply_symm_apply _
  change value u p (generator i) (stdSimplex.const 1 0 _) = _
  rw [← a,value_leg u p h]
  exact (SSet.yonedaEquiv (X:=S) (n:=⦋1⦌)).apply_symm_apply (f i)

theorem vertices (d : K J ⟶ S) (i : J) :
    S.δ 0 (d.app _ (generator i)) = d.app (op ⦋0⦌) (node one _) ∧
    S.δ 1 (d.app _ (generator i)) = d.app (op ⦋0⦌) (node zero _) := by
  have a (j : Fin 2) : (K.{u} J).δ j (generator i) = node (endpt (if j = 0 then 1 else 0)) _ := by
    apply ULift.ext
    apply ComposableArrows.ext₀
    fin_cases j <;> rfl
  constructor
  · exact (congrFun (d.naturality (SimplexCategory.δ (0 : Fin 2)).op) _).symm.trans
      (congrArg (d.app _) (a 0))
  exact (congrFun (d.naturality (SimplexCategory.δ (1 : Fin 2)).op) _).symm.trans
    (congrArg (d.app _) (a 1))

end GLCFoundations.BranchRect
