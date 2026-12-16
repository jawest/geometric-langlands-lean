import GLCAffineCartierRoundTrip

/-!
# Realization detects matching arrows

On each chart, evaluate the equalizer map on sections above the whole
chart. Surjectivity of the projection reduces equality to equality on
tilde numerators, which detects the affine module map.
-/

open CategoryTheory AlgebraicGeometry Opposite GLCSchemeModulePullback
open GLCAffineTildeHomUnique
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Signed
open Punctured TwoChart Geometry Regular Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

section
variable {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j] {M N : X.Modules} {F : Z.Modules}

private theorem detect_on_top (a : F ⟶ (push j).obj M) (u v : M ⟶ N)
    (ha : Function.Bijective (a.val.app (op j.opensRange)))
    (h : a ≫ (push j).map u = a ≫ (push j).map v) :
    ∀ x : Sec M ⊤, u.val.app (op ⊤) x = v.val.app (op ⊤) x := by
  have ht : ∀ x : Sec M (j ⁻¹ᵁ j.opensRange),
      u.val.app (op _) x = v.val.app (op _) x := by
    intro x
    obtain ⟨y, rfl⟩ := ha.2 x
    exact congrArg (fun t : F ⟶ (push j).obj N => t.val.app (op j.opensRange) y) h
  rw [Scheme.Hom.preimage_opensRange] at ht
  exact ht

end

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "O" => ordinary k
local notation "H" => intersection k

private theorem chart_detect {C D : Chart (baseOpen k)} (u v : C ⟶ D)
    (h : ∀ x : Sec (chartSheaf C) ⊤,
      (chartArrow u).val.app (op ⊤) x = (chartArrow v).val.app (op ⊤) x) :
    u.affine = v.affine := by
  ext x
  apply numerator_injective D.affine
  exact (tilde_numerator u.affine x).symm.trans
    ((h (numerator C.affine ⊤ x)).trans (tilde_numerator v.affine x))

theorem descend_injective {P Q : Modules k} :
    Function.Injective (fun f : P ⟶ Q => descend O f) := by
  intro f g h
  change descend O f = descend O g at h
  apply matching_ext
  · apply chart_detect f.zero g.zero
    apply detect_on_top (chartMap k Side.zero) (fst O P)
    · exact left_bijective H ((O).iso P) (infinityFrame P) _ le_rfl
    · rw [← descend_fst, ← descend_fst, h]
  · apply chart_detect f.infinity g.infinity
    apply detect_on_top (chartMap k Side.infinity) (snd O P)
    · exact right_bijective H ((O).iso P) (infinityFrame P) _ le_rfl
    · rw [← descend_snd, ← descend_snd, h]

instance ordinaryFaithful (k : Type u) [Field k] : (realize (ordinary k)).Faithful where
  map_injective := fun h => descend_injective h

instance underlyingFaithful (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    (forgetPairs k p).Faithful where
  map_injective := fun h => forget_injective h

end
end GLCAffineCartier.Signed
