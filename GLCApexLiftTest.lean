import GLCApexLiftComparison

/-! # A rational cocone outside the strict image forces a moving path -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath

namespace Test
open FieldStages.Rational (U)
abbrev target := Weights.Rational.vertex
abbrev maps := actual U U target

def trace (a : maps _⦋0⦌) : (fiber U U) _⦋1⦌ :=
  (movie U U target).app _ (maps.σ 0 a,ULift.up (𝟙 ⦋1⦌))

theorem trace_face (a : maps _⦋0⦌) (i : Fin 2) :
    (fiber U U).δ i (trace a) = (endpoint _ i.rev ≫ movie U U target).app _ a := by
  have h : I.map (SimplexCategory.δ i).op (ULift.up (𝟙 _)) = Span.clock (op ⦋0⦌) i.rev := by
    apply ULift.ext
    change (_ : ⦋0⦌ ⟶ ⦋1⦌) = _
    ext j : 3;fin_cases j;fin_cases i <;> rfl
  have e : maps.δ i (maps.σ 0 a) = a := by
    fin_cases i
    · exact congrFun (maps.δ_comp_σ_self (i := (0 : Fin 1))) a
    exact congrFun (maps.δ_comp_σ_succ (i := (0 : Fin 1))) a
  refine (congrFun ((movie U U target).naturality (SimplexCategory.δ i).op)
    (maps.σ 0 a,ULift.up (𝟙 _))).symm.trans ?_
  exact congrArg ((movie U U target).app _) (Prod.ext e h)

/-- Even at the chosen lift, a path to a strict family cannot be constant. -/
theorem nondegenerate (a : maps _⦋0⦌) :
    (fiber U U).δ 1 (trace a) = target ∧
    (fiber U U).δ 0 (trace a) = (outMap U U).app _ ((projection U U target).app _ a) ∧
    ¬ ∃ x, (fiber U U).σ 0 x = trace a := by
  have l : (fiber U U).δ 1 (trace a) = target :=
    (trace_face a 1).trans ((congrFun (NatTrans.congr_app (movie_left U U target) _) a).trans
      (point_zero target))
  have r := (trace_face a 0).trans (congrFun (NatTrans.congr_app (movie_right U U target) _) a)
  refine ⟨l,r,?_⟩
  rintro ⟨x,h⟩
  rw [← h] at l r
  have u : x = target := (congrFun ((fiber U U).δ_comp_σ_succ (i := (0 : Fin 1))) x).symm.trans l
  exact Weights.Rational.outside ⟨(red U U).app _ ((projection U U target).app _ a),
    r.symm.trans ((congrFun ((fiber U U).δ_comp_σ_self (i := (0 : Fin 1))) x).trans u)⟩

theorem witness : ∃ a : maps _⦋0⦌, ¬ ∃ x, (fiber U U).σ 0 x = trace a :=
  ⟨center U U target,(nondegenerate _).2.2⟩

end Test

end GLCFoundations.FieldStages.Weights.Transport
