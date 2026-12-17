import GLCProjectiveDualPairs

/-! All-open comparison of a transported additive operation with its two chart operators. The source still uses the original line transition. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)

open Cohomology
variable {Y : Scheme.{u}} {F F' : Side.{u} → Y.Modules} {G G' : Y.Modules}
    (r a : ∀ i, F i ⟶ G) (b : ∀ i, F' i ⟶ G') (e : ∀ i, F i ≅ F' i) (g : G ≅ G')
    (h : ∀ i, (e i).hom ≫ b i = a i ≫ g.hom)
    (d : ∀ i, SectionOp (F i)) (f : SectionOp G) (w : Covariant r a d f)
include h w

def converted : underlying (pairs r) ⟶ underlying (pairs b) :=
  additive r a d f w ≫ forgetMap (pairsIso a b e g h).hom

theorem converted_chart (U : Y.Opens) (s : Sec (pairs r) U) (i : Side.{u}) :
    (pr b i).val.app (op U) ((converted r a b e g h d f w).val.app (op U) s) =
    (e i).hom.val.app (op U) ((d i).app U ((pr r i).val.app (op U) s)) := by
  let z := operation r a d f w U s
  have p := congrArg (fun l : pairs a ⟶ F' i => l.val.app (op U) z)
    (forward_pr a b e g h i)
  refine p.trans ?_
  exact congrArg ((e i).hom.val.app (op U)) (operation_chart r a d f w U s i)

end
end GLC1.ProjectiveLine.DualForms
