import GLCSpectralSplitConormal
import GLCSpectralLaurentAction

/-!
# Agreement of the actual Tor action with the conormal action

This compares the augmentation-preserving coefficient-algebra substitutions
on the actual degree-one Tor object and the ideal modulo its square.
-/

open CategoryTheory LaurentPolynomial
open scoped TensorProduct

namespace GLCSpectral.LaurentUnit.Conormal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

variable (k : Type u) [Field k]
local notation "A" => LaurentPolynomial k
attribute [local instance 5] residue
attribute [local instance high] Semiring.toModule
local notation "I" => RingHom.ker (algebraMap A k)

variable (F : Lift k) (f : LaurentPolynomial k →ₐ[k] LaurentPolynomial k) (hf : f.toRingHom = F.sub)

include hf in
theorem preserves_ideal : I ≤ Ideal.comap f.toRingHom I := by
  intro a ha
  change atOne k (f a) = 0
  change atOne k a = 0 at ha
  change atOne k (f.toRingHom a) = 0
  rw [hf, F.preserves]
  exact ha

def conormalMap : Ideal.Cotangent I →ₗ[k] Ideal.Cotangent I :=
  Ideal.mapCotangent I I f (preserves_ideal k F f hf)

theorem maps_equation :
    conormalMap k F f hf (Ideal.toCotangent I (equation k)) =
      F.factor • Ideal.toCotangent I (equation k) := by
  rw [conormalMap, Ideal.mapCotangent_toCotangent, ← map_smul]
  congr 1
  apply Subtype.ext
  change f.toRingHom (T 1 - 1) = F.factor * (T 1 - 1)
  rw [hf, F.relation, mul_comm]

theorem maps_coordinate (c : Ideal.Cotangent I) :
    linearCoordinate k (conormalMap k F f hf c) =
      atOne k F.factor * linearCoordinate k c := by
  let a : k := linearCoordinate k c
  have e : c = C a • Ideal.toCotangent I (equation k) := by
    apply (linearCoordinate k).injective
    rw [map_smul, linearCoordinate_equation]
    change a = atOne k (C a) * 1
    rw [atOne_C, mul_one]
  have e' : (C a : A) • Ideal.toCotangent I (equation k) =
    a • Ideal.toCotangent I (equation k) := by
    exact IsScalarTower.algebraMap_smul A a _
  conv_lhs => rw [e, e', map_smul, maps_equation k F f hf, smul_comm a F.factor, ← e']
  rw [map_smul, map_smul, linearCoordinate_equation]
  change atOne k F.factor * (atOne k (C a) * 1) = atOne k F.factor * a
  rw [atOne_C, mul_one]

open Derived.Change

/-- The comparison intertwines true bundled Tor change with the conormal map
on every class. -/
theorem natural (x : TorLine k) :
    fromTor k (changeTor k F.sub F.preserves x) =
      conormalMap k F f hf (fromTor k x) := by
  let a : k := (Derived.torOne k).hom x
  have e : cls k a = x := by
    change ((Derived.torOne k).hom ≫ (Derived.torOne k).inv) x = x
    rw [Iso.hom_inv_id]
    rfl
  apply (linearCoordinate k).injective
  rw [maps_coordinate k F f hf]
  change (linearCoordinate k) ((linearCoordinate k).symm _) =
    atOne k F.factor * (linearCoordinate k) ((linearCoordinate k).symm _)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [← e, acts]
  change (Derived.torOne k).hom (cls k (atOne k F.factor * a)) =
    atOne k F.factor * (Derived.torOne k).hom (cls k a)
  rw [coordinate, coordinate]

def squareAlg : A →ₐ[k] A where
  toRingHom := (square k).sub
  commutes' a := by
    change eval₂ C (isUnit_T 2).unit (C a) = C a
    rw [eval₂_C]

/-- The two conormal maps detect the signs on the distinguished class. -/
theorem signed_coordinates :
    linearCoordinate k (conormalMap k (square k) (squareAlg k) rfl
      (Ideal.toCotangent I (equation k))) = (2 : k) ∧
    linearCoordinate k (conormalMap k (inverse k) invert.toAlgHom rfl
      (Ideal.toCotangent I (equation k))) = (-1 : k) := by
  simp [maps_coordinate, linearCoordinate_equation, square, inverse, one_add_one_eq_two]

end
end GLCSpectral.LaurentUnit.Conormal
