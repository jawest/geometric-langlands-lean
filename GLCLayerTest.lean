import GLCLayerTracks
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
namespace Example
open Square.Rational (N side side_faces actualPath coefficient coefficient_eq C)
open FiberCone.Cospan (line)
open Rational (rim triangleDiagram)

/-- All boundary maps factor through the same map to the old
subcomplex, including the degenerate faces. -/
theorem common_wall (p q : Label) :
    tag _ p ≫ tracks.wall = tag _ q ≫ tracks.wall := by
  apply NatTrans.ext
  funext t x
  apply Subtype.ext
  exact congrFun (NatTrans.congr_app ((same p).symm.trans (same q)) t) x

/-- Labels and the repeated vertex remain detectable on the
three-simplices, even though the boundary maps agree strictly. -/
theorem repeats (p q : Label) (i j : Fin 3) :
    N.σ i (side p.val) = N.σ j (side q.val) ↔ p = q ∧ i = j := by
  constructor
  · intro e
    have h : tracks.image p (t := op ⦋3⦌) (SimplexCategory.σ i) ∉ old.obj _ :=
      (tracks.fresh _ _).mpr (SimplexCategory.epi_iff_surjective.mp inferInstance)
    obtain ⟨a,b⟩ := tracks.unique (l := q) (ψ := SimplexCategory.σ j) h e
    refine ⟨a,?_⟩
    have h₁ := congrArg (fun f : ⦋3⦌ ⟶ ⦋2⦌ => f.toOrderHom 1) b
    have h₂ := congrArg (fun f : ⦋3⦌ ⟶ ⦋2⦌ => f.toOrderHom 2) b
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim ((by decide : ¬ _) h₁)
      | exact False.elim ((by decide : ¬ _) h₂)
  rintro ⟨rfl,rfl⟩
  rfl

/-- Every diagram on this shape has a colimit. In particular its
inclusion into the rational nerve retains the nonconstant tracks. -/
theorem all (d : (tracks.next : SSet) ⟶ N) : HasColimit d :=
  tracks.attach d (rim_range_colimit (rim ≫ triangleDiagram) _)

theorem regression :
    Infinite Label ∧ IsPushout tracks.wall (Cells.rim Label 2) tracks.old tracks.cells ∧
    HasColimit tracks.next.ι ∧
    (∀ p q : Label, tag _ p ≫ tracks.wall = tag _ q ≫ tracks.wall) ∧
    (∀ p : Label, SSet.yonedaEquiv (tag _ p ≫ tracks.cells ≫ tracks.next.ι) = side p.val ∧
      coefficient p.val = p.val ∧ side p.val ∈ N.nonDegenerate 2) ∧
    (∀ (p q : Label) (i j : Fin 3),
      N.σ i (side p.val) = N.σ j (side q.val) ↔ p = q ∧ i = j) := by
  refine ⟨infinite,tracks.pushout,all _,common_wall,fun p => ⟨?_,coefficient_eq _,genuine p⟩,repeats⟩
  change N.map (𝟙 ⦋2⦌).op (side p.val) = _
  rw [op_id,FunctorToTypes.map_id_apply]

end Example

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
