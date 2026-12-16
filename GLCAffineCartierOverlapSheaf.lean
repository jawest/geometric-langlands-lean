import GLCAffineCartierRegular

/-!
# The two restriction operators on the actual punctured chart

With Y = 1/X, the infinity operator in the common frame is −X² times
the zero operator. This equation is checked on all sections, including
local fractions, using the two actual adjoint sheaf maps.
-/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat Polynomial GLCAffineOperator
open GLCAffineTildeHomUnique GLCSchemeModulePullback GLCSchemeModuleComposition
namespace GLCAffineCartier.Regular
open Punctured TwoChart Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

section
variable {R S : Type u} [CommRing R] [CommRing S] {p : ℕ} [NeZero p]
  (M : ModuleCat.{u} R) (N : ModuleCat.{u} S)
  (D : Operator R p M) (E : Operator S p N) (φ : R →+* S)
local notation "g" => Spec.map (CommRingCat.ofHom φ)

private theorem top_smul (r : S) (x : N) :
    numerator N ⊤ (r • x) = StructureSheaf.toOpen S ⊤ r • numerator N ⊤ x := by
  apply Subtype.ext
  funext q
  change LocalizedModule.mkLinearMap q.1.asIdeal.primeCompl N (r • x) =
    algebraMap S (Localization.AtPrime q.1.asIdeal) r •
      LocalizedModule.mkLinearMap q.1.asIdeal.primeCompl N x
  rw [algebraMap_smul, map_smul]

private theorem twisted (a : tilde M ⟶ (push g).obj (tilde N)) (f : M → N)
    (e : ∀ x, a.val.app (op ⊤) (numerator M ⊤ x) = numerator N ⊤ (f x))
    (r : S) (h : ∀ x, f (D.op x) = r • E.op (f x)) :
    Horizontal (action M D) (((action N E).scale r).direct g) a := by
  apply numerator_test M _ _ _ (action_power M D) (direct_power (scale_power (action_power N E) r) φ)
  intro x
  rw [action_numerator, e, e, h, top_smul]
  exact congrArg (fun y : Sec (tilde N) ⊤ => StructureSheaf.toOpen S ⊤ r • y)
    (action_numerator N E ⊤ (f x)).symm

private theorem straight (a : tilde M ⟶ (push g).obj (tilde N)) (f : M → N)
    (e : ∀ x, a.val.app (op ⊤) (numerator M ⊤ x) = numerator N ⊤ (f x))
    (h : ∀ x, f (D.op x) = E.op (f x)) :
    Horizontal (action M D) ((action N E).direct g) a := by
  apply numerator_test M _ _ _ (action_power M D) (direct_power (action_power N E) φ)
  intro x
  rw [action_numerator, e, e, h]
  exact (action_numerator N E ⊤ (f x)).symm

end

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p] (P : Connections k p)
local notation "Q" => forgetPair P
local notation "j" => algebraMap k[X] (AwayX k)
local notation "e₀" => Classical.choose (zero_comparison Q)
local notation "e₁" => Classical.choose (infinity_comparison Q)

theorem zero_covariant :
    Horizontal (chartAction P.zero) ((overlapAction P.zero).direct (zeroMap k))
      ((schemeAdj (zeroMap k)).homEquiv _ _ (e₀).hom) :=
  straight _ _ (affine P.zero.affine) (laurentOp P.zero) (j) _
    (chartValue (forgetChart P.zero)) (zero_comparison Q).choose_spec (chart_comm P.zero)

theorem infinity_covariant :
    Horizontal (chartAction P.infinity)
      (((overlapAction P.zero).scale (factor k)).direct (infinityMap k))
      ((schemeAdj (infinityMap k)).homEquiv _ _ (e₁).hom) :=
  twisted _ _ (affine P.infinity.affine) (laurentOp P.zero) ((inversion k).comp (j)) _
    (fun x => reverseChange Q (chartValue (forgetChart P.infinity) x))
    (infinity_comparison Q).choose_spec (factor k) (reverse_comm P)

end
end GLCAffineCartier.Regular
