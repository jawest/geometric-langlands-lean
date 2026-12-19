import GLCLinearPostFunctor
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.LinearPost
open scoped Classical Spaces TensorProduct
open SimplicialModule (underlying)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable (A B D E : Ch k)
open CoherentNerve CoherentNerve.Cocones
variable {K : SSet.{u+1}} (d : K ⟶ ambient k)

/-- Apply the linear representable on the full category of cocones. -/
abbrev lift : under d ⟶ under (d ≫ toModules A) :=
  Spaces.push (toModules A) d

theorem lift_target :
    lift A d ≫ target (d ≫ toModules A) = target d ≫ toModules A := rfl

/-- The entire coherent leg on a cell z, for any apex parameter n. -/
theorem lift_cell (c : ConeData d n) (z : K.obj t) :
    ((lift A d).app (op ⦋n⦌) c).cells.app t z =
      (toModules A).app (op (block t.unop.len n)) (c.cells.app t z) := rfl

theorem diagram_eq : (d ≫ toModules A) ≫ toKan k = d ≫ Spaces.toSpaces A := by
  rw [assoc,forget_eq]

/-- Forget the linear structure on a whole cocone, identifying the base
diagram by the checked equality of maps of simplicial sets. -/
def forgetCocones : under (d ≫ toModules A) ⟶ under (d ≫ Spaces.toSpaces A) :=
  Spaces.push (toKan k) _ ≫ restrict (𝟙 K) (by rw [id_comp,diagram_eq])

theorem lift_forget :
    lift A d ≫ forgetCocones A d = Spaces.push (Spaces.toSpaces A) d := by
  apply NatTrans.ext
  funext t c
  apply ConeData.ext
  · exact congrFun (NatTrans.congr_app (forget_eq A) (op ⦋t.unop.len⦌)) c.tip
  apply NatTrans.ext
  funext s z
  exact congrFun (NatTrans.congr_app (forget_eq A) (op (block s.unop.len t.unop.len)))
    (c.cells.app s z)

/-- The restriction of each thickening path in a coherent simplex
acts by the degreewise linear postcomposition formula. -/
theorem path_value (c : (ambient k) _⦋n⦌)
    (i j : SimplicialThickening (ULift.{u} (Fin (n+1))))
    (q : (sHom i j).obj t) (f : t ⟶ s) (x : (M A (c.obj i)).obj s) :
    atMap ((((toModules A).app _ c).map i j).app t q) f x =
      post A (c.obj i) (c.obj j) s ((c.map i j).app s ((sHom i j).map f q)) x := by
  exact congrArg (fun g => post A (c.obj i) (c.obj j) s g x)
    (congrFun ((c.map i j).naturality f) q).symm

/-- Evaluate the lifted action at the identity, before forgetting. -/
theorem recovers (g : (M A D).obj t) :
    atMap ((act A A D).app t g) (𝟙 t) ((eId SSet A).app t PUnit.unit) = g :=
  (apply_act A A D g _).trans (congrFun (NatTrans.congr_app (e_id_comp SSet A D) t) g)

end GLCFoundations.LinearPost
