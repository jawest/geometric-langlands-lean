import GLCLayerCopies
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

/-- The boundary condition concerns only the listed cells. No global
dimension assumption on the old subcomplex is needed. -/
structure Cells (A : K.Subcomplex) (n : ℕ) (J : Type u) where
  x : J → K _⦋n⦌
  distinct : Function.Injective x
  outside : ∀ j, x j ∉ A.obj _
  boundary : ∀ j {t : SimplexCategoryᵒᵖ} (θ : t.unop ⟶ ⦋n⦌),
    ¬ Function.Surjective θ.toOrderHom → K.map θ.op (x j) ∈ A.obj t

namespace Cells
variable (c : Cells A n J)

def image (j : J) (θ : t.unop ⟶ ⦋n⦌) := K.map θ.op (c.x j)

theorem pull (j : J) (θ : t.unop ⟶ ⦋n⦌) (φ : t ⟶ s) :
    K.map φ (c.image j θ) = c.image j (φ.unop ≫ θ) := by
  rw [image,image,op_comp,FunctorToTypes.map_comp_apply]
  rfl

theorem section_image (j : J) {θ : t.unop ⟶ ⦋n⦌} {r : ⦋n⦌ ⟶ t.unop}
    (h : r ≫ θ = 𝟙 _) : K.map r.op (c.image j θ) = c.x j := by
  rw [image,← FunctorToTypes.map_comp_apply,← op_comp,h,op_id,FunctorToTypes.map_id_apply]

theorem fresh (j : J) (θ : t.unop ⟶ ⦋n⦌) :
    c.image j θ ∉ A.obj t ↔ Function.Surjective θ.toOrderHom := by
  refine ⟨fun h => Classical.byContradiction fun e => h (c.boundary j θ e),?_⟩
  intro e h
  obtain ⟨r,hr,_⟩ := Cylinder.Cell.section_at e 0
  exact c.outside j ((c.section_image j hr) ▸ (A.map r.op h :
    K.map r.op (c.image j θ) ∈ A.obj _))

theorem same_section {j l : J} {θ ψ : t.unop ⟶ ⦋n⦌} {r : ⦋n⦌ ⟶ t.unop}
    (e : c.image j θ = c.image l ψ) (h : r ≫ θ = 𝟙 _) :
    r ≫ ψ = 𝟙 _ := by
  have q : c.image l (t := op ⦋n⦌) (r ≫ ψ) = c.x j :=
    (c.pull l ψ r.op).symm.trans ((congrArg (K.map r.op) e.symm).trans (c.section_image j h))
  have a : c.image l (t := op ⦋n⦌) (r ≫ ψ) ∉ A.obj _ := by rw [q];exact c.outside j
  letI := SimplexCategory.epi_iff_surjective.mpr ((c.fresh _ _).mp a)
  exact SimplexCategory.eq_id_of_epi _

/-- Both the label and the degeneracy operator can be recovered,
even when all the faces of several cells have been identified. -/
theorem unique {j l : J} {θ ψ : t.unop ⟶ ⦋n⦌} (h : c.image j θ ∉ A.obj t)
    (e : c.image j θ = c.image l ψ) : j = l ∧ θ = ψ := by
  have s := (c.fresh _ _).mp h
  constructor
  · obtain ⟨r,hr,_⟩ := Cylinder.Cell.section_at s 0
    exact c.distinct ((c.section_image j hr).symm.trans
      ((congrArg (K.map r.op) e).trans (c.section_image l (c.same_section e hr))))
  ext i : 3
  obtain ⟨r,hr,w⟩ := Cylinder.Cell.section_at s i
  have b := congrArg (fun q : ⦋n⦌ ⟶ ⦋n⦌ => q.toOrderHom (θ.toOrderHom i)) (c.same_section e hr)
  change ψ.toOrderHom (r.toOrderHom (θ.toOrderHom i)) = θ.toOrderHom i at b
  rw [w] at b
  exact b.symm

end Cells

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
