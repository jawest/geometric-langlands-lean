import GLCApexNetSolve
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.ApexNet
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open Span.Under (D drop D_face)
open Neighborhood (Window)
open Cylinder (Cell)
variable {K S P X : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {x : Local d} {p : P ⟶ Index K}

namespace Draft
variable (a : Draft x p)

/-- A new degeneracy starts in exactly the window of its generator. -/
theorem back (c : Cell a.dom n) (θ : t.unop ⟶ ⦋n⦌) (h : c.atMap θ ∉ a.dom.obj t) :
    first p (c.atMap θ) ≤ first p c.x := by
  obtain ⟨r,hr,_⟩ := Cylinder.Cell.section_at ((c.fresh θ).mp h) 0
  have q := step p r.op (c.atMap θ)
  rw [Cell.atMap,← FunctorToTypes.map_comp_apply,← op_comp,hr,op_id,
    FunctorToTypes.map_id_apply] at q
  exact q

theorem add (c : Cell a.dom n) :
    ∃ b : Draft x p, a ≤ b ∧ c.x ∈ b.dom.obj _ := by
  obtain ⟨w,ew,hw⟩ := a.solve c
  let A := Cylinder.Part.enlarge c
  have cover (t) (z : A.obj t) (h : z.val ∉ a.dom.obj t) :
      ∃ θ : t.unop ⟶ ⦋n⦌, c.atMap θ = z.val := z.property.resolve_left h
  have back' (t) (z : A.obj t) (h : z.val ∉ a.dom.obj t) :
      first p z.val ≤ first p c.x := by
    obtain ⟨θ,e⟩ := cover t z h
    rw [← e] at h ⊢
    exact a.back c θ h
  let f (t) (z : A.obj t) i (l : i ≤ first p z.val) :=
    if h : z.val ∈ a.dom.obj t then a.val _ h i l
    else (U d i).map (cover t z h).choose.op ((cut d (l.trans (back' t z h))).app _ w)
  have old (t) (z : A.obj t) (h : z.val ∈ a.dom.obj t) i l :
      f t z i l = a.val _ h i l := dif_pos h
  have cell (t) (z : A.obj t) (θ) (e : c.atMap θ = z.val) i l (k : i ≤ first p c.x) :
      f t z i l = (U d i).map θ.op ((cut d k).app _ w) := by
    obtain ⟨z,hz⟩ := z
    change c.atMap θ = z at e
    subst z
    unfold f
    split
    next h =>
      exact (a.lower _ h k (step p θ.op c.x)).symm.trans
        ((congrArg ((cut d k).app _) (hw θ h)).trans
          (FunctorToTypes.naturality _ _ (cut d k) θ.op w))
    next h =>
      have q := (cover t ⟨_,hz⟩ h).choose_spec
      exact congrArg (fun g : t.unop ⟶ ⦋n⦌ => (U d i).map g.op ((cut d k).app _ w))
        (c.unique h q.symm).symm
  refine ⟨⟨A,fun {t} z h => f t ⟨z,h⟩,?_,?_,?_⟩,
    ⟨fun _ _ e => .inl e,fun t z e => old t ⟨z,.inl e⟩ e⟩,
    .inr ⟨𝟙 _,by rw [Cell.atMap,op_id,FunctorToTypes.map_id_apply]⟩⟩
  all_goals dsimp only
  · intro t z h i j e l
    by_cases hz : z ∈ a.dom.obj t
    · rw [old t ⟨z,h⟩ hz,old t ⟨z,h⟩ hz]
      exact a.lower _ _ _ _
    obtain ⟨θ,r⟩ := cover t ⟨z,h⟩ hz
    have k := l.trans (back' t ⟨z,h⟩ hz)
    rw [cell _ _ _ r j l k,cell _ _ _ r i _ (e.trans k),FunctorToTypes.naturality]
    rfl
  · intro t s φ z h i l
    let y : A.obj s := ⟨_,A.map φ h⟩
    by_cases hz : z ∈ a.dom.obj t
    · rw [old t ⟨z,h⟩ hz,old _ y (a.dom.map φ hz)]
      exact a.nat _ _ _ _ _
    obtain ⟨θ,e⟩ := cover t ⟨z,h⟩ hz
    have r : c.atMap (φ.unop ≫ θ) = y.val := (c.restrict θ φ).symm.trans (congrArg (P.map φ) e)
    have k := l.trans (back' t ⟨z,h⟩ hz)
    rw [cell _ _ _ e i l k,cell _ _ _ r i _ k,op_comp,FunctorToTypes.map_comp_apply]
    rfl
  intro z h i l
  by_cases hz : z ∈ a.dom.obj _
  · rw [old _ ⟨z,h⟩ hz]
    exact a.base _ _ _ _
  obtain ⟨θ,e⟩ := cover _ ⟨z,h⟩ hz
  have k := l.trans (back' _ ⟨z,h⟩ hz)
  have r : θ = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
    obtain ⟨j,hj⟩ := (c.fresh θ).mp (fun q => hz ((show c.atMap θ = z from e) ▸ q)) 0
    ext t : 3
    rw [Subsingleton.elim (α := Fin 1) t j]
    exact hj
  rw [cell _ _ _ e i l k,r,← FunctorToTypes.naturality]
  change (cut d k).app _ (start w) = _
  rw [ew]
  apply x.at_eq
  change c.atMap θ = z at e
  rw [← e,r]
  exact (first_start p c.x).symm

end Draft

end GLCFoundations.ApexNet
