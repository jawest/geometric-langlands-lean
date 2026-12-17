import GLCTorusProduct
import GLCLaurentProductPower

/-! # Low-arity comparison with the Laurent Kähler computations

The three pullbacks from arity one to two, the unit, and the square
map are checked on the actual forms. The product uses the orientation
dlog X₁ ∧ dlog X₂ of the Laurent exterior square.
-/

set_option warningAsError true
open SimplexCategory KaehlerDifferential GLCLaurentProduct
open GLC1.ProjectiveLine GLC1.ProjectiveLine.Forms
namespace GLCTorusAtlas
noncomputable section
universe u
variable {k : Type u} [Field k]

def oneForm (ω : Form k 1 1) : Ω[LaurentPolynomial k⁄k] := coeff ω • logX k

def pairForm (ω : Form k 2 1) : Ω[R k⁄k] :=
  invariant k (readOne ω (Pi.basisFun k (Fin 2) 0)) (readOne ω (Pi.basisFun k (Fin 2) 1))

theorem pair_closed (ω : Form k 2 1) : curl k (pairForm ω) = 0 := invariant_closed k _ _

theorem faces (ω : Form k 1 1) :
    pairForm (pull k 1 (δ (0 : Fin 3)) ω) = pullForm k (second k) (oneForm ω) ∧
    pairForm (pull k 1 (δ (1 : Fin 3)) ω) = pullForm k (mu k) (oneForm ω) ∧
    pairForm (pull k 1 (δ (2 : Fin 3)) ω) = pullForm k (first k) (oneForm ω) := by
  obtain ⟨a,b,c,_⟩ := invariant_pull k (coeff ω) (coeff ω)
  rw [oneForm, a, b, c]
  rw [pairForm, back, back, pairForm, middle, middle, pairForm, front, front]
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem unit (ω : Form k 1 1) :
    pull k 1 (σ (0 : Fin 1)) ω = 0 ∧ pullForm k (atOne k) (oneForm ω) = 0 :=
  ⟨above (n := 0) (p := 1) (by decide) _, (invariant_pull k (coeff ω) 0).2.2.2.1⟩

theorem power_two (ω : Form k 1 1) :
    oneForm (square ω) = pullForm k (Power.laurent k 2) (oneForm ω) := by
  rw [square_scale, oneForm, oneForm, (invariant_pull k (coeff ω) 0).2.2.2.2.2,
    coeff, AlternatingMap.smul_apply, smul_eq_mul, pow_one, two_mul]
  rfl

theorem product_wedge (ω η : Form k 1 1) :
    algebraMap k (R k) (coeff (concat ω η)) =
      -wedge k (pullForm k (first k) (oneForm ω)) (pullForm k (second k) (oneForm η)) := by
  rw [oneForm, oneForm, (invariant_pull k (coeff ω) (coeff η)).1,
    (invariant_pull k (coeff ω) (coeff η)).2.1, wedge_invariant, concat_coeff]
  simp

end
end GLCTorusAtlas
