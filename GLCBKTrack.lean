import GLCBKDetector

/-! # A homotopy track carrying prescribed edges on the individual cells -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {k : Type u} [Field k] (T X : CochainComplex (ModuleCat.{u} k) ℤ)
variable {m n t : SimplexCategoryᵒᵖ}

abbrev node (j : vectors X) := Over (atom X j)

def probe (j : vectors X) (a : node X j) : total T X ⟶ coord T X j where
  app n x := (get T X x j).app n (atObject {j} a n,ULift.up (𝟙 n.unop))
  naturality := by
    intro n m θ
    funext x
    change (get T X ((total T X).map θ x) j).app m (atObject {j} a m,ULift.up (𝟙 m.unop)) =
      (coord T X j).map θ ((get T X x j).app n (atObject {j} a n,ULift.up (𝟙 n.unop)))
    rw [get_map,← FunctorToTypes.naturality]
    change (get T X x j).app m (atObject {j} a m,ULift.up (𝟙 _ ≫ θ.unop)) =
      (get T X x j).app m (atObject {j} a m,ULift.up (θ.unop ≫ 𝟙 _))
    rw [id_comp,comp_id]

def fst (A B : SSet.{u}) : A ⊗ B ⟶ A where
  app _ p := p.1
  naturality _ _ _ := rfl

variable (z : ∀ j, (coord T X j) _⦋1⦌)

def sample : (total T X) _⦋0⦌ :=
  pack T X (P := domain (Idx X) (op ⦋0⦌)) (fun j =>
    fst _ _ ≫ detect {j} ≫ SSet.yonedaEquiv.symm (z j))

theorem sample_get (j : vectors X) :
    get T X (sample T X z) j = fst _ _ ≫ detect {j} ≫ SSet.yonedaEquiv.symm (z j) :=
  read_pack T X (P := domain (Idx X) (op ⦋0⦌)) (fun i =>
    fst _ _ ≫ detect {i} ≫ SSet.yonedaEquiv.symm (z i)) j

/-- Apply the actual cylinder to the constant edge at the chosen vertex
and the identity edge of the interval. -/
def track : (total T X) _⦋1⦌ :=
  (cylinder T X).app (op ⦋1⦌) ((total T X).σ 0 (sample T X z),ULift.up (𝟙 ⦋1⦌))

theorem track_probe (j : vectors X) (a : node X j) (h : a.left.unop ≠ {j}) :
    (probe T X j a).app (op ⦋1⦌) (track T X z) = z j := by
  let t : time.{u} (op ⦋1⦌) := ULift.up (𝟙 ⦋1⦌)
  let θ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.σ 0).op
  change (get T X (move T X ((total T X).map θ (sample T X z)) t) j).app (op ⦋1⦌)
    (atObject {j} a _,t) = _
  rw [get_move,get_map,sample_get]
  change (SSet.yonedaEquiv.symm (z j)).app (op ⦋1⦌)
    ((detect {j}).app (op ⦋1⦌) (slide {j} (atObject {j} a _) t)) = _
  rw [detect_slide _ _ h]
  exact SSet.yonedaEquiv.apply_symm_apply (z j)

end GLCFoundations.FieldStages.BK
