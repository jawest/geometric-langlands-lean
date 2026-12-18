import GLCProjectiveCubicHorizontal
import GLCProjectiveCubicRead

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! The global group of all automorphisms of this line is the group
of scalar units. This argument uses no chosen local form for the maps. -/

variable {s : Weights R}

def onEdge (f : glued s ≅ glued s) (i : Side.{u}) : (LaurentPolynomial R)ˣ :=
  Units.map (res R i).toMonoidHom (read f i)

theorem commute (f : glued s ≅ glued s) (i : Side.{u}) :
    f.hom ≫ proj s i ≫ boundary s i =
      (proj s i ≫ boundary s i) ≫ center (onEdge f i) := by
  rw [← Category.assoc, (read_iff f (read f) i).mp rfl, Category.assoc, Category.assoc]
  exact congrArg (fun x => proj s i ≫ x)
    (bring_natural (chart R i) (opening R i) (common R) (route R i)
      (Effective.edge (res R i) (s i)) (Effective.edge (res R i) (s i))
      (Effective.scale (read f i).val) (Effective.scale (onEdge f i).val)
      (Effective.scale_square _ _ _ _ _ (mul_comm _ _)))

theorem detect_center (s : Weights R) (i : Side.{u}) {b c : (LaurentPolynomial R)ˣ}
    (h : (proj s i ≫ boundary s i) ≫ center b = (proj s i ≫ boundary s i) ≫ center c) :
    b = c := by
  let l := readOverlap s i ≪≫ toCommon s i
  have e : (schemeAdj (common R)).homEquiv _ _ l.hom = proj s i ≫ boundary s i :=
    Effective.comparison (chart R) (opening R) (common R) (route R) (square R) (toCommon s) i
  apply Units.ext
  apply Effective.scale_injective
  apply (cancel_epi l.hom).mp
  apply ((schemeAdj (common R)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right, e]
  exact h

theorem agree (f : glued s ≅ glued s) : onEdge f Side.zero = onEdge f Side.infinity := by
  have w : proj s Side.zero ≫ boundary s Side.zero =
      proj s Side.infinity ≫ boundary s Side.infinity := (Effective.pb _).w
  apply detect_center s Side.zero
  rw [← commute, w, commute]

theorem constant_read (f : glued s ≅ glued s) :
    ∀ i, read f i = const (origin (read f Side.zero)) := by
  have eq : product (read f Side.zero)⁻¹ (read f Side.infinity) =
      product (1 : R[X]ˣ)⁻¹ 1 := by
    change (shared (read f Side.zero)⁻¹) * onEdge f Side.infinity = _
    rw [← agree]
    change (Units.map toLaurent.toMonoidHom (read f Side.zero)⁻¹) *
      Units.map toLaurent.toMonoidHom (read f Side.zero) = _
    rw [map_inv,inv_mul_cancel,inv_one,product,map_one,map_one,one_mul]
  obtain ⟨a,b⟩ := ambiguity _ _ _ _ (map_one _) eq
  rw [one_mul] at a b
  intro i
  cases i
  · exact a
  · exact b

theorem scalar_square (s : Weights R) (c : Rˣ) :
    Aligned s s (fun _ => const c) (shared (const c)) := by
  intro i
  cases i
  · exact mul_comm _ _
  · change _ * invert (C c.val).toLaurent = (C c.val).toLaurent * _
    rw [toLaurent_C,LaurentPolynomial.invert_C,mul_comm]

def scalar (s : Weights R) (c : Rˣ) : glued s ≅ glued s :=
  iso (scalar_square s c)

theorem scalar_read (s : Weights R) (c : Rˣ) (i : Side.{u}) :
    read (scalar s c) i = const c := congrFun (read_iso _) i

def scalars (s : Weights R) : Rˣ ≃ (glued s ≅ glued s) where
  toFun := scalar s
  invFun f := origin (read f Side.zero)
  left_inv c := by dsimp only; rw [scalar_read,origin_const]
  right_inv f := read_injective (funext fun i =>
    (scalar_read s _ i).trans (constant_read f i).symm)

theorem reduction (s : Weights R) (I : Ideal R) (c : Rˣ) :
    Preserves I (scalar s c) ↔ c.val - 1 ∈ I := by
  rw [preserves_iff]
  simp only [scalar_read]
  refine ⟨fun h => ?_,fun h _ => near_const h⟩
  simpa only [origin_const] using (h Side.zero).origin_mem

end
end GLC1.ProjectiveLine.Cubic
