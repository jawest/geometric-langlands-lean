import GLCAffineCartierImage

/-! A p-flat chart operator on an associated sheaf is recovered on
polynomial numerators. Agreement extends to every open by clearing
denominators using p-th powers. -/

open CategoryTheory AlgebraicGeometry ModuleCat Polynomial Opposite
open GLCAffineTildeHomEquiv GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient
namespace GLCAffineCartier.Recovery
open Regular Geometry Punctured TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  (A : ModuleCat.{u} k[X]) (L : FlatChart k p (tilde A))

private def whole : A ≃ₗ[k[X]] Global (tilde A) :=
  LinearEquiv.ofBijective (numeratorMap A).hom (Full.numerator_bijective A)

private def readOp : A →+ A :=
  (whole A).symm.toLinearMap.toAddMonoidHom.comp
    ((L.D.app ⊤).comp (whole A).toLinearMap.toAddMonoidHom)

private theorem read_apply (x : A) :
    numerator A ⊤ (readOp A L x) = L.D.app ⊤ (numerator A ⊤ x) :=
  (whole A).apply_symm_apply (L.D.app ⊤ (numerator A ⊤ x))

private theorem read_leibniz (a : k[X]) (x : A) :
    readOp A L (a • x) = derivative' a • x + a • readOp A L x := by
  have sm (b : k[X]) (y : A) : numerator A ⊤ (b • y) =
      StructureSheaf.toOpen k[X] ⊤ b • numerator A ⊤ y := (whole A).map_smul b y
  have add (y z : A) : numerator A ⊤ (y + z) = numerator A ⊤ y + numerator A ⊤ z :=
    (whole A).map_add y z
  apply numerator_injective A
  rw [read_apply, add, sm, sm, sm, read_apply, L.leibniz, derive_toOpen]
  rfl

def readDifferential : Differential k p := by
  letI : Module k A := Module.compHom A (algebraMap k k[X])
  letI : IsScalarTower k k[X] A := IsScalarTower.of_compHom k k[X] A
  exact {
    carrier := A
    conn := {
      op := {
        toAddHom := (readOp A L).toAddHom
        map_smul' := by
          intro c x
          change readOp A L (C c • x) = C c • readOp A L x
          rw [read_leibniz, show derivative' (C c) = 0 from derivative_C, zero_smul, zero_add] }
      leibniz := read_leibniz A L }
    nil := by
      intro x
      have h : Function.Semiconj (numerator A ⊤) (readOp A L) (L.D.app ⊤) := read_apply A L
      exact numerator_injective A ((h.iterate_right p x).trans
        ((L.nil ⊤ _).trans (map_zero (whole A)).symm)) }

theorem flat_powers {F : (Spec (.of k[X])).Modules} (D : FlatChart k p F) :
    Powers (R := k[X]) p D.D := by
  intro U a x
  rw [D.leibniz, derive_toOpen, show (scalar k p).op (a ^ p) = 0 from
    power_closed derivative' a, map_zero, zero_smul, zero_add]

theorem read_sections :
    Horizontal L.D (regularChart (readDifferential A L)).D (𝟙 (tilde A)) := by
  apply numerator_test A _ _ _ (flat_powers L) (action_power _ _)
  intro x
  exact (read_apply A L x).symm.trans
    (action_numerator A (affine (readDifferential A L)) ⊤ x).symm

end
end GLCAffineCartier.Recovery
