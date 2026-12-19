import GLCOverlapInitial
import GLCSpacesTest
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

/-- Lift an actual moving parameter at the apex into a right space,
choosing the endpoint by the initial lift. -/
theorem lift_parameter {p : X ⟶ Y} (hp : BeforeLast p) (b : X _⦋0⦌)
    {x z : Y _⦋0⦌} (eq : p.app _ b = x) (w : (Right.space x z) _⦋1⦌) :
    ∃ y, p.app _ y = z ∧ ∃ v : (Right.space (S := X) b y) _⦋1⦌, p.app _ v.val = w.val := by
  subst x
  let a := (Right.space _ z).δ 1 w
  obtain ⟨f,s,h⟩ := Assembly.lift_edge hp b a.val (Assembly.start_zero a)
  let y := X.δ 0 f
  have k : p.app _ y = z := (congrFun (p.naturality (SimplexCategory.δ 0).op) f).trans
    ((congrArg (Y.δ 0) h).trans (Assembly.target_zero a))
  let u : (Right.space b y) _⦋0⦌ := ⟨f,by
    change X.map (Right.initial 0).op f = X.map (down 0).op b
    rw [Lifting.initial_face,show down 0 = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply]
    exact s,by
      erw [show tip 0 = SimplexCategory.δ 0 from by ext i : 3; fin_cases i; rfl];rfl⟩
  let w' : (Right.space (p.app _ b) (p.app _ y)) _⦋1⦌ :=
    ⟨w.val,w.property.1,w.property.2.trans k.symm⟩
  let t := Maps.act p b y
  let v := Assembly.constant (Λ[1,0] : SSet) u
  let l := SSet.yonedaEquiv.symm w'
  haveI := Lifting.BeforeLast.right hp b y (0 : Fin 2)
  have sq : CommSq v Λ[1,0].ι t l := by
    constructor
    apply SSet.horn.hom_ext
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    change t.app _ (Cylinder.point u (op ⦋0⦌)) = _
    rw [Assembly.point_zero]
    exact Subtype.ext h
  have r : t.app _ (SSet.yonedaEquiv sq.lift) = w' := by
    rw [← SSet.yonedaEquiv_comp,sq.fac_right]
    exact Equiv.apply_symm_apply _ _
  exact ⟨y,k,SSet.yonedaEquiv sq.lift,congrArg Subtype.val r⟩

/-- The zeroth face of the specified parameter boundary recovers
the original edge. Every returned solution has this exact value. -/
def rim {R : SSet.{u+1}} (v : R _⦋1⦌) : (∂Δ[2] : SSet) ⟶ R :=
  (∂Δ[2]).ι ≫ SSet.yonedaEquiv.symm (R.σ 0 v)

theorem rim_zero {R : SSet.{u+1}} (v : R _⦋1⦌) :
    (rim v).app (op ⦋1⦌) (SimplicialModule.Boundary.face 0) = v := by
  unfold rim
  rw [Cocones.face_eval]
  exact Fixed.face0 R v 0

end GLCFoundations.FilteredField.Overlap
