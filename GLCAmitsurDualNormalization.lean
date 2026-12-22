import GLCAmitsurCanonicalCosimplicialComparison
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.CategoryTheory.Abelian.Opposite

/-! Horizontal normalization of cosimplicial objects via the actual dual Moore complex. -/
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
namespace GLCAmitsurDualNormalization
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
variable {C : Type u} [Category.{v} C] [Abelian C]
local notation "down" => ComplexShape.down ℕ
local notation "up" => ComplexShape.up ℕ
local notation "U" => HomologicalComplex.unopFunctor C down

/-- Dualize an actual chain homotopy, reversing its off-diagonal coordinates. -/
def unopHomotopy {P Q : ChainComplex Cᵒᵖ ℕ} {f g : P ⟶ Q} (h : Homotopy f g) :
    Homotopy ((U).map f.op) ((U).map g.op) where
  hom i j := (h.hom j i).unop
  zero i j w := by rw [h.zero j i w, unop_zero]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, add_zero]
      have he := congrArg Quiver.Hom.unop (h.comm 0)
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
        unop_add, unop_comp] at he
      exact he
    | succ n =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex]
      have he := congrArg Quiver.Hom.unop (h.comm (n+1))
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        unop_add, unop_add, unop_comp, unop_comp] at he
      change (f.f (n+1)).unop =
        (Q.d (n+2) (n+1)).unop ≫ (h.hom (n+1) (n+2)).unop +
          (h.hom n (n+1)).unop ≫ (P.d (n+1) n).unop + (g.f (n+1)).unop
      rw [add_comm ((Q.d (n+2) (n+1)).unop ≫ (h.hom (n+1) (n+2)).unop)]
      exact he

/-- Mathlib's chain-level homotopy equivalence transports to cochains. -/
def unopEquiv {P Q : ChainComplex Cᵒᵖ ℕ} (e : HomotopyEquiv P Q) :
    HomotopyEquiv P.unop Q.unop where
  hom := (U).map e.inv.op
  inv := (U).map e.hom.op
  homotopyHomInvId := by
    have h := unopHomotopy e.homotopyHomInvId
    rw [op_comp, Functor.map_comp, show (𝟙 P).op = 𝟙 (op P) from rfl, (U).map_id (op P)] at h
    exact h
  homotopyInvHomId := by
    have h := unopHomotopy e.homotopyInvHomId
    rw [op_comp, Functor.map_comp, show (𝟙 Q).op = 𝟙 (op Q) from rfl, (U).map_id (op Q)] at h
    exact h

abbrev dual (X : CosimplicialObject C) : SimplicialObject Cᵒᵖ :=
  (cosimplicialSimplicialEquiv C).functor.obj (op X)

/-- Mathlib's alternating coface complex equals the dual alternating face
complex degreewise, with identity comparison maps. -/
def dualAlternatingIso (X : CosimplicialObject C) :
    ((AlgebraicTopology.alternatingFaceMapComplex Cᵒᵖ).obj (dual X)).unop ≅
      (AlgebraicTopology.alternatingCofaceMapComplex C).obj X :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m h
    have hm : n+1=m := h
    subst m
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    symm
    change ((AlgebraicTopology.AlternatingFaceMapComplex.obj (dual X)).d (n+1) n).unop =
      (AlgebraicTopology.AlternatingCofaceMapComplex.obj X).d n (n+1)
    unfold AlgebraicTopology.AlternatingFaceMapComplex.obj
      AlgebraicTopology.AlternatingCofaceMapComplex.obj
    rw [ChainComplex.of_d, CochainComplex.of_d]
    exact (AlgebraicTopology.AlternatingCofaceMapComplex.d_eq_unop_d X n).symm)

section Abelian

/-- The genuine normalized cochains, defined by dualizing Mathlib's Moore complex. -/
abbrev normalized (X : CosimplicialObject C) : CochainComplex C ℕ :=
  (U).obj (op ((AlgebraicTopology.normalizedMooreComplex Cᵒᵖ).obj (dual X)))

/-- The normalized and unnormalized columns are horizontally homotopy
equivalent in the coefficient category. -/
def normalizedEquiv (X : CosimplicialObject C) :
    HomotopyEquiv (normalized X) ((AlgebraicTopology.alternatingCofaceMapComplex C).obj X) :=
  (unopEquiv (C := C) (P := (AlgebraicTopology.normalizedMooreComplex Cᵒᵖ).obj (dual X))
    (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := dual X))).trans (HomotopyEquiv.ofIso (dualAlternatingIso X))

end Abelian

end
end GLCAmitsurDualNormalization
