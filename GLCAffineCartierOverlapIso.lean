import GLCAffineCartierReframe
import GLCAffineCartierNumerators

/-! Extract a Laurent-linear equivalence from an actual overlap isomorphism,
retaining its action on infinity-chart numerators. -/

open CategoryTheory AlgebraicGeometry ModuleCat Opposite Polynomial GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLCAffineTildeHomUnique GLCAffineTildeFunctor
namespace GLCAffineCartier.Recovery
open TwoChart Punctured Geometry Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

section
variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}

private theorem tilde_left (t : tilde M ≅ tilde N) (f : M ⟶ N) (g : N ⟶ M)
    (hf : (tildeFunctor R).map f = t.hom) (hg : (tildeFunctor R).map g = t.inv) :
    Function.LeftInverse g f := by
  intro x
  apply numerator_injective M
  rw [← tilde_numerator, ← tilde_numerator, hf, hg]
  exact Regular.iso_cancel t ⊤ _

theorem tilde_linear (t : tilde M ≅ tilde N) :
    ∃ e : M ≃ₗ[R] N, ∀ m, t.hom.val.app (op ⊤) (numerator M ⊤ m) = numerator N ⊤ (e m) := by
  obtain ⟨a, ha⟩ := Full.tilde_full M t.hom
  obtain ⟨b, hb⟩ := Full.tilde_full N t.inv
  let e := LinearEquiv.ofBijective a.hom
    ⟨(tilde_left t a b ha hb).injective, (tilde_left t.symm b a hb ha).surjective⟩
  exact ⟨e, fun m => by rw [← ha]; exact tilde_numerator a m⟩

end

variable {k : Type u} [Field k] (C D : Chart (baseOpen k))
local notation "p₀" => zeroMap k
local notation "p₁" => infinityMap k

theorem zeroIso_exists :
    ∃ z : (pull p₀).obj (chartSheaf C) ≅ tilde (laurentModule C),
      ∀ x : C.affine, ((schemeAdj p₀).homEquiv _ _ z.hom).val.app (op ⊤)
        (numerator C.affine ⊤ x) = numerator (laurentModule C) ⊤ (chartValue C x) :=
  chart_compare C (laurentModule C) (RingEquiv.refl _) (AddEquiv.refl _) fun a x =>
    (act_polynomial C.overlap.property a x).symm

theorem invertedIso_exists :
    ∃ z : (pull p₁).obj (chartSheaf D) ≅ tilde (inverted D),
      ∀ x : D.affine, ((schemeAdj p₁).homEquiv _ _ z.hom).val.app (op ⊤)
        (numerator D.affine ⊤ x) = numerator (inverted D) ⊤ (chartValue D x) := by
  let σ : AwayX k ≃+* AwayX k := { inversion k with
    invFun := inversion k
    left_inv := inversion_involutive k
    right_inv := inversion_involutive k }
  exact chart_compare D (inverted D) σ (AddEquiv.refl _) (inverted_smul D)

theorem read_infinity (t : (pull p₁).obj (chartSheaf D) ≅ tilde (laurentModule C)) :
    ∃ e : inverted D ≃ₗ[AwayX k] laurentModule C, ∀ x : D.affine,
      ((schemeAdj p₁).homEquiv _ _ t.hom).val.app (op ⊤) (numerator D.affine ⊤ x) =
        numerator (laurentModule C) ⊤ (e (chartValue D x)) := by
  obtain ⟨z, hz⟩ := invertedIso_exists D
  let d := z.symm ≪≫ t
  obtain ⟨e, he⟩ := tilde_linear d
  refine ⟨e, fun x => ?_⟩
  have h : t.hom = z.hom ≫ d.hom := by
    change _ = z.hom ≫ z.inv ≫ _
    rw [Iso.hom_inv_id_assoc]
  rw [h, Adjunction.homEquiv_naturality_right]
  change d.hom.val.app (op ⊤) (((schemeAdj p₁).homEquiv _ _ z.hom).val.app (op ⊤) _) = _
  rw [hz, he]

end
end GLCAffineCartier.Recovery
