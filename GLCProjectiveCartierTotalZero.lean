import GLCProjectiveCartierTotalContraction
import GLCProjectiveCartierTotalTwists

/-! The surviving chart functions are precisely the diagonal constants. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open scoped Cech
open Equalizer
local notation "A" => sheaf k 0
local notation "B" => sheaf k (-2)

theorem chart_constants (x : C₀ k A) :
    δ A x = 0 ↔ ∃! a : k, (pairIso k 0).symm (DeRham.diagonal k a) = x := by
  have h : δ A x = 0 ↔ Cech.sectionDifference k 0 (pairIso k 0 x) = 0 := by
    rw [← compare, ← map_zero (overlapIso k 0), (overlapIso k 0).injective.eq_iff]
  rw [h]
  constructor
  · intro hx
    have h' : DeRham.dZero k (pairIso k 0 x) = 0 := by
      refine Prod.ext hx (DeRham.forms_injective k ?_)
      change Cech.sectionDifference k (-2) (DeRham.chartD k _) =
        Cech.sectionDifference k (-2) 0
      rw [DeRham.square, hx, map_zero, map_zero]
    obtain ⟨a, ha⟩ := (DeRham.degreeZero k).surjective ⟨_, h'⟩
    refine ⟨a, (pairIso k 0).symm_apply_eq.mpr (congrArg Subtype.val ha), ?_⟩
    intro b hb
    exact (DeRham.degreeZero k).injective (Subtype.ext
      (((pairIso k 0).symm_apply_eq.mp hb).trans (congrArg Subtype.val ha).symm))
  · rintro ⟨a, rfl, _⟩
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg Prod.fst (DeRham.diagonal_closed k a)

variable {k} {M N : (model k).Modules} {d : M ⟶ N}
variable (t : Retraction (sheaf k 0) (sheaf k (-2)) d)

def constant : k →ₗ[k] C₀ k M :=
  (faces t.i).comp ((pairIso k 0).symm.toLinearMap.comp (DeRham.diagonal k))

theorem constant_closed (a : k) : d₀ d (constant t a) = 0 := by
  let x := (pairIso k 0).symm (DeRham.diagonal k a)
  have h : δ (sheaf k 0) x = 0 := by
    apply (overlapIso k 0).injective
    rw [compare, map_zero]
    unfold x
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg Prod.fst (DeRham.diagonal_closed k a)
  change (δ M (faces t.i x), faces d (faces t.i x)) = (0, 0)
  rw [square, h, map_zero, faces_comp, t.id_zero]
  rfl

def degreeZero : k ≃ₗ[k] LinearMap.ker (d₀ d) := by
  let g := (constant t).codRestrict (LinearMap.ker (d₀ d)) (constant_closed t)
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro a b hab
    have e := congrArg (fun x => faces t.r x) (congrArg Subtype.val hab)
    let f := fun a => (pairIso k 0).symm (DeRham.diagonal k a)
    change faces t.r (faces t.i (f a)) = faces t.r (faces t.i (f b)) at e
    rw [faces_comp, faces_comp, t.ir] at e
    exact (DeRham.degreeZero k).injective
      (Subtype.ext ((pairIso k 0).symm.injective (show f a = f b from e)))
  · rintro ⟨x, hx⟩
    change d₀ d x = 0 at hx
    have h : δ (sheaf k 0) (faces t.r x) = 0 := by
      rw [square, show δ M x = 0 from congrArg Prod.fst hx, map_zero]
    obtain ⟨a, ha, _⟩ := (chart_constants k _).mp h
    refine ⟨a, Subtype.ext ?_⟩
    change faces t.i ((pairIso k 0).symm (DeRham.diagonal k a)) = x
    rw [ha]
    have e := t.contract₀ x
    rwa [hx, map_zero, zero_add] at e

end
end GLC1.ProjectiveLine.Cartier.Pushed
