import GLCAffineCartierRestrictionMaps
import GLCAffineCartierLaurentMaps
import GLCAffineCartierNumerators

/-!
# The Laurent square recovered from a sheaf map

Read a sheaf map on both charts via the chart isomorphisms.
On the zero chart the overlap map is localization. Transport the square
through the common overlap isomorphism, and test the resulting infinity
square on numerators.
-/

open CategoryTheory AlgebraicGeometry Opposite ModuleCat Polynomial GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeFunctor GLCAffineTildeHomUnique
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Full
open TwoChart Punctured Geometry Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

variable {k : Type u} [Field k] {P Q : Modules k}
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "p₀" => zeroMap k
local notation "p₁" => infinityMap k
local notation "H" => intersection k

def zeroPart (f : sheaf P ⟶ sheaf Q) : chartSheaf P.zero ⟶ chartSheaf Q.zero :=
  inFrame (pull j₀) (recoverZero P) (recoverZero Q) f

def infinityPart (f : sheaf P ⟶ sheaf Q) : chartSheaf P.infinity ⟶ chartSheaf Q.infinity :=
  inFrame (pull j₁) (recoverInfinity P) (recoverInfinity Q) f

private theorem chart_lift {C D : Chart (baseOpen k)} (t : chartSheaf C ⟶ chartSheaf D) :
    ∃ a : C ⟶ D, t = chartArrow a := by
  obtain ⟨a, ha⟩ := tilde_full C.affine t
  exact ⟨affineLift a, ha.symm⟩

/-- The two maps induce the same sheaf morphism on the Laurent overlap,
in the common frames supplied by the presentation. -/
def Compatible (a : chartSheaf P.zero ⟶ chartSheaf Q.zero)
    (b : chartSheaf P.infinity ⟶ chartSheaf Q.infinity) : Prop :=
  inFrame (pull p₀) (zeroFrame P) (zeroFrame Q) a =
    inFrame (pull p₁) (infinityFrame P) (infinityFrame Q) b

theorem restrictions_compatible (f : sheaf P ⟶ sheaf Q) :
    Compatible (P := P) (Q := Q) (zeroPart f) (infinityPart f) := by
  let t := inFrame (pull p₀) (zeroFrame P) (zeroFrame Q) (zeroPart f)
  have h := (adjoint_iff p₀ (zeroFrame P) (zeroFrame Q) (zeroPart f) t).mp rfl
  have ht := (overlap_iff j₀ p₀ (p₀ ≫ j₀) rfl (recoverZero P) (recoverZero Q)
    (zeroFrame P) (zeroFrame Q) f (zeroPart f) t rfl).mp h
  rw [recover_transition P, recover_transition Q] at ht
  exact ((adjoint_iff p₁ (infinityFrame P) (infinityFrame Q) (infinityPart f) t).mpr
    ((overlap_iff j₁ p₁ (p₀ ≫ j₀) (H).w.symm (recoverInfinity P) (recoverInfinity Q)
      (infinityFrame P) (infinityFrame Q) f (infinityPart f) t rfl).mpr ht)).symm

variable (u : P.zero ⟶ Q.zero) (v : P.infinity ⟶ Q.infinity)

private theorem localize_zero :
    chartArrow u ≫ (schemeAdj p₀).homEquiv _ _ (zeroFrame Q).hom =
      (schemeAdj p₀).homEquiv _ _ (zeroFrame P).hom ≫ (push p₀).map ((tildeFunctor (AwayX k)).map (laurentMap u)) := by
  apply hom_ext_of_numerator
  intro x
  have he : laurentMap u (chartValue P.zero x) = chartValue Q.zero (u.affine x) :=
    chart_natural u x
  change ((schemeAdj p₀).homEquiv _ _ (zeroFrame Q).hom).val.app (op ⊤)
      (((tildeFunctor k[X]).map u.affine).val.app (op ⊤) (numerator P.zero.affine ⊤ x)) =
    ((tildeFunctor (AwayX k)).map (laurentMap u)).val.app (op ⊤)
      (((schemeAdj p₀).homEquiv _ _ (zeroFrame P).hom).val.app (op ⊤)
        (numerator P.zero.affine ⊤ x))
  rw [tilde_numerator, (zero_comparison Q).choose_spec, (zero_comparison P).choose_spec,
    tilde_numerator, he]

private theorem infinity_natural
    (h : Compatible (P := P) (Q := Q) (chartArrow u) (chartArrow v)) :
    chartArrow v ≫ (schemeAdj p₁).homEquiv _ _ (infinityFrame Q).hom =
      (schemeAdj p₁).homEquiv _ _ (infinityFrame P).hom ≫
        (push p₁).map ((tildeFunctor (AwayX k)).map (laurentMap u)) := by
  apply (adjoint_iff p₁ (infinityFrame P) (infinityFrame Q) (chartArrow v) _).mp
  exact h.symm.trans ((adjoint_iff p₀ (zeroFrame P) (zeroFrame Q) (chartArrow u) _).mpr
    (localize_zero (P := P) (Q := Q) u))

theorem recovered_numerators
    (h : Compatible (P := P) (Q := Q) (chartArrow u) (chartArrow v))
    (x : P.infinity.affine) :
    laurentMap u (reverseChange P (chartValue P.infinity x)) =
      reverseChange Q (chartValue Q.infinity (v.affine x)) := by
  have he := congrArg (fun t : chartSheaf P.infinity ⟶ (push p₁).obj (common Q) =>
    t.val.app (op ⊤) (numerator P.infinity.affine ⊤ x)) (infinity_natural (P := P) (Q := Q) u v h)
  change ((schemeAdj p₁).homEquiv _ _ (infinityFrame Q).hom).val.app (op ⊤)
      (((tildeFunctor k[X]).map v.affine).val.app (op ⊤) (numerator P.infinity.affine ⊤ x)) =
    ((tildeFunctor (AwayX k)).map (laurentMap u)).val.app (op ⊤)
      (((schemeAdj p₁).homEquiv _ _ (infinityFrame P).hom).val.app (op ⊤)
        (numerator P.infinity.affine ⊤ x)) at he
  rw [tilde_numerator, (infinity_comparison Q).choose_spec, (infinity_comparison P).choose_spec,
    tilde_numerator] at he
  exact numerator_injective (laurentModule Q.zero) he.symm

theorem recover_parts (a : chartSheaf P.zero ⟶ chartSheaf Q.zero)
    (b : chartSheaf P.infinity ⟶ chartSheaf Q.infinity)
    (h : Compatible (P := P) (Q := Q) a b) :
    ∃ t : P ⟶ Q, a = chartArrow t.zero ∧ b = chartArrow t.infinity := by
  obtain ⟨u, rfl⟩ := chart_lift a
  obtain ⟨v, rfl⟩ := chart_lift b
  exact ⟨⟨u, v, forward_square (P := P) (Q := Q) u v
    (recovered_numerators (P := P) (Q := Q) u v h)⟩, rfl, rfl⟩

end
end GLCAffineCartier.Full
