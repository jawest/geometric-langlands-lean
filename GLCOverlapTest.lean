import GLCOverlapWindow
import GLCOverlapParameter
import GLCProbeTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right ( tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open SpaceBridge (Out)
open SimplicialCategory

def filling {b y : X _⦋0⦌} (v : (Right.space b y) _⦋1⦌) :
    (Δ[2] : SSet.{u+1}) ⟶ Right.space b y :=
  SSet.yonedaEquiv.symm ((Right.space b y).σ 0 v)

/-- Move across any comparison edge and return, keeping the full boundary
and the specific nonconstant face, even though the interior filler may change. -/
def Replay (p : X ⟶ Y) {b y : X _⦋0⦌} (v : (Right.space b y) _⦋1⦌) : Prop :=
  ∀ q (e : X _⦋1⦌), X.δ 1 e = q → X.δ 0 e = b →
  ∃ N : (Δ[2] : SSet) ⟶ Right.space q y,
    Match p e (∂Δ[2]) (rim v) (filling v ≫ Maps.act p b y) N ∧
    ∃ H : (Δ[2] : SSet) ⟶ Right.space b y, (∂Δ[2]).ι ≫ H = rim v ∧
      H ≫ Maps.act p b y = filling v ≫ Maps.act p b y ∧
      H.app (op ⦋1⦌) (SimplicialModule.Boundary.face 0).val = v

theorem replay [SSet.Quasicategory X] {p : X ⟶ Y} (hp : BeforeLast p)
    {b y : X _⦋0⦌} (v : (Right.space b y) _⦋1⦌) : Replay p v := by
  intro q e s l
  have r : Solved p (∂Δ[2]) (rim v) (filling v ≫ Maps.act p b y) := ⟨filling v,rfl,rfl⟩
  obtain ⟨N,a⟩ := necessary s l r
  obtain ⟨H,h,k⟩ := restore hp s l a
  exact ⟨N,a,H,h,k,(congrFun (NatTrans.congr_app h _) (SimplicialModule.Boundary.face 0)).trans (rim_zero v)⟩

theorem moving_image {U V : Spaces.Kan.{u}} (v : (sHom U V) _⦋1⦌)
    (h : ¬ ∃ a, (sHom U V).σ 0 a = v) :
    ¬ ∃ a, (Right.hom U V).σ 0 a = (Right.toRight U V).app (op ⦋1⦌) (ULift.up v) := by
  rintro ⟨a,c⟩
  let R := Right.hom U V
  let f := Right.toRight U V
  let x := (sHom U V).δ 0 v
  have s : a = f.app (op ⦋0⦌) (ULift.up x) :=
    ((Fixed.reflexive R a 0).symm.trans (congrArg (R.δ 0) c)).trans
      (congrFun (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) (ULift.up v)).symm
  apply h
  refine ⟨x,?_⟩
  have e := (congrFun (f.naturality (SimplexCategory.σ (0 : Fin 1)).op)
    (ULift.up x)).trans ((congrArg (R.σ 0) s.symm).trans c)
  exact congrArg ULift.down (Right.toRight_injective (X := U) (Y := V) (op ⦋1⦌) e)

abbrev pointDiagram (x : S _⦋0⦌) : Δ[0] ⟶ S := SSet.yonedaEquiv.symm x

theorem starts (x : S _⦋0⦌) :
    (Cocones.target (pointDiagram x)).app _ (lastCone (pointDiagram x)) = x := by
  rw [lastCone_vertex, pointDiagram,Equiv.apply_symm_apply]
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ from by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _,op_id,FunctorToTypes.map_id_apply]

/-- The same source, boundary and comparison edge admit no match if
the prescribed overlap collapses this particular face. -/
def Blocked (p : X ⟶ Y) {b y : X _⦋0⦌} (v : (Right.space b y) _⦋1⦌) : Prop :=
  ∀ q (e : X _⦋1⦌), X.δ 1 e = q → X.δ 0 e = b →
  ∀ h : (Δ[2] : SSet) ⟶ Right.space (p.app _ b) (p.app _ y),
    (∃ a, (Right.space (p.app _ b) (p.app _ y)).σ 0 a =
      h.app (op ⦋1⦌) (SimplicialModule.Boundary.face 0).val) →
    ∀ N : (Δ[2] : SSet) ⟶ Right.space q y, ¬ Match p e (∂Δ[2]) (rim v) h N

theorem blocked {p : X ⟶ Y} (hp : BeforeLast p) {b y : X _⦋0⦌}
    (v : (Right.space b y) _⦋1⦌) {x z : Y _⦋0⦌} (a : p.app _ b = x) (c : p.app _ y = z)
    (w : (Right.space x z) _⦋1⦌) (r : p.app _ v.val = w.val)
    (nondeg : ¬ ∃ j, (Right.space x z).σ 0 j = w) : Blocked p v := by
  subst x z
  rintro q e s l h ⟨j,t⟩ N u
  obtain ⟨H,i,k⟩ := restore hp s l u
  have g : H.app (op ⦋1⦌) (SimplicialModule.Boundary.face 0).val = v :=
    (congrFun (NatTrans.congr_app i _) (SimplicialModule.Boundary.face 0)).trans (rim_zero v)
  refine nondeg ⟨j,t.trans ?_⟩
  rw [← k,NatTrans.comp_app]
  change (Maps.act p b y).app _ (H.app (op ⦋1⦌) (SimplicialModule.Boundary.face 0).val) = w
  rw [g]
  exact Subtype.ext r

def Carries {x z : S _⦋0⦌} (w : (Right.space x z) _⦋1⦌) : Prop :=
  ∃ y, ∃ v : (Out (lastCone (pointDiagram x)) y) _⦋1⦌,
    (Cocones.target (pointDiagram x)).app _ ((rim v).app _ (SimplicialModule.Boundary.face 0)).val = w.val ∧
    Replay (Cocones.target (pointDiagram x)) v ∧ Blocked (Cocones.target (pointDiagram x)) v

theorem carries [SSet.Quasicategory S] {x z : S _⦋0⦌} (w : (Right.space x z) _⦋1⦌)
    (nondeg : ¬ ∃ j, (Right.space x z).σ 0 j = w) : Carries w := by
  let d := pointDiagram x
  letI := Assembly.under_quasi d
  obtain ⟨y,k,v,h⟩ := lift_parameter (Assembly.target_lifts d) (lastCone d) (starts x) w
  exact ⟨y,v,by rw [rim_zero]; exact h,replay (Assembly.target_lifts d) v,
    blocked (Assembly.target_lifts d) v (starts x) k w h nondeg⟩

namespace Rational
open Spaces.Rational (source moving)
local notation "Z" => Spaces.Rational.target

abbrev path (j : ℕ) : (Right.hom source Z) _⦋1⦌ :=
  (Right.toRight source Z).app (op ⦋1⦌) (ULift.up (moving j))

theorem signed (j : ℕ) :
    FieldStages.Weights.Telescope.Test.coeff j (Spaces.Rational.read.app (op ⦋1⦌) (moving j)) = -1 ∧
    (¬ ∃ a, (Right.hom source Z).σ 0 a = path j) ∧ Carries (path j) := by
  letI := Spaces.quasicategory.{0}
  have h := moving_image (U := source) (V := Z) (moving j) (Spaces.Rational.regression j).2
  exact ⟨(Spaces.Rational.regression j).1,h,carries (path j) h⟩
end Rational

end GLCFoundations.FilteredField.Overlap
