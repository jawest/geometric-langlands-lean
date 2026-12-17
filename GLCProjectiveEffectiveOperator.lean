import GLCProjectiveEffectivePairs
import GLCProjectiveEffectiveLeibniz
import GLCProjectiveCohomologyResolution

/-! A sectionwise operator on matching pairs gives a map of abelian sheaves. Express the Leibniz rule after projection to the two jointly injective chart factors. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)

open Cohomology
variable {Y : Scheme.{u}} {F : Side.{u} → Y.Modules} {G : Y.Modules}
    (r s : ∀ i, F i ⟶ G) (d : ∀ i, SectionOp (F i)) (e : SectionOp G)
    (h : Covariant r s d e)
include h in
def additive : underlying (pairs r) ⟶ underlying (pairs s) :=
  ⟨{ app := fun U => AddCommGrp.ofHom (operation r s d e h U.unop)
     naturality := by
       intro U V i
       apply ConcreteCategory.hom_ext
       exact fun x => operation_res r s d e h i.unop x }⟩

theorem descend {S T V : Scheme.{u}} (i : T ⟶ V) (j : S ⟶ T) (l : S ⟶ V)
    (w : j ≫ i = l) {M : T.Modules} {N : S.Modules}
    (a b : M ⟶ (push j).obj N) (D : SectionOp M) (E : SectionOp N)
    (he : ∀ U x, b.val.app (op U) (D.app U x) = (E.direct j).app U (a.val.app (op U) x))
    (U : V.Opens) (x : Sec ((push i).obj M) U) :
    (bring i j l w b).val.app (op U) ((D.direct i).app U x) =
      (E.direct l).app U ((bring i j l w a).val.app (op U) x) := by
  subst l
  exact he (i ⁻¹ᵁ U) x

/-- The correction term is da times the section, computed over the
actual inverse image of the open under the chart inclusion. -/
theorem projected {R K : Type u} [CommRing R] [Field K] [Algebra K R]
    (j : Spec (.of R) ⟶ Y) (δ : Derivation K R R) (c : R)
    {S T : Y.Modules} (p : S ⟶ (push j).obj (tilde (ModuleCat.of R R)))
    (q : T ⟶ (push j).obj (tilde (ModuleCat.of R R))) (U : Y.Opens)
    (D : Sec S U →+ Sec T U) (hD : ∀ x, q.val.app (op U) (D x) =
      ((localOp δ c).direct j).app U (p.val.app (op U) x))
    (a : Γ(Y,U)) (x : Sec S U) :
    q.val.app (op U) (D (a • x)) =
      scalarD δ (j ⁻¹ᵁ U) (j.app U a) •
        (show Sec (tilde (ModuleCat.of R R)) (j ⁻¹ᵁ U) from p.val.app (op U) x) +
      j.app U a • (show Sec (tilde (ModuleCat.of R R)) (j ⁻¹ᵁ U) from q.val.app (op U) (D x)) := by
  rw [hD, hD]
  have hm := (p.val.app (op U)).hom.map_smul a x
  rw [hm]
  exact leibniz δ c _ (j.app U a) _

end
end GLC1.ProjectiveLine.Effective
