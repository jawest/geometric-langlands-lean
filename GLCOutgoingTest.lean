import GLCOutgoingMatching

/-! # An outgoing edge with infinitely many nondegenerate coordinates -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
namespace GLCFoundations.FieldStages.Outgoing.Rational
open scoped Classical
open Opposite Simplicial CochainComplex.HomComplex HomologicalComplex
open FieldStages.Rational (U)

def coordinate (j : vectors U) : Cochain (cell U j) U (-1) :=
  Cochain.mk fun i _ _ =>
    if h : i = j.1 then (singleObjXIsoOfEq _ j.1 (ModuleCat.of ℚ ℚ) i h).hom else 0

abbrev edge (j : vectors U) : simplex U (cell U j) 1 :=
  cochainEdge ℚ (cell U j) U (coordinate j)

theorem nondegenerate (j : vectors U) :
    ¬ ∃ z, ((mappingModule ℚ (cell U j) U).σ 0).hom z = edge j := by
  rintro ⟨z,h⟩
  have e := simplexRead_degenerate ℚ (cell U j) U 0 z
  rw [h,edge,simplexRead_cochainEdge] at e
  have r := Cochain.congr_v e j.1 (j.1 + -1) rfl
  simp only [coordinate,Cochain.mk_v,dite_true,Cochain.zero_v] at r
  let a := singleObjXIsoOfEq (ComplexShape.up ℤ) j.1 (ModuleCat.of ℚ ℚ) j.1 rfl
  have v : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by
    rw [← a.inv_hom_id,show a.hom = 0 from r,comp_zero]
  exact one_ne_zero (α := ℚ) (congrArg (fun f => ModuleCat.Hom.hom f (1 : ℚ)) v)

theorem outside (s : Finset (vectors U)) : ∃ j : vectors U, j ∉ s := by
  obtain ⟨i,hi⟩ := Infinite.exists_not_mem_finset (s.image Sigma.fst)
  let b := zeroDifferentialHomologyIso (fun _ => ModuleCat.of ℚ ℚ) i
  haveI : Nontrivial (U.homology i) := b.toLinearEquiv.symm.injective.nontrivial
  let j : vectors U := ⟨i,(basis U i).index_nonempty.some⟩
  exact ⟨j,fun hj => hi (Finset.mem_image.mpr ⟨j,hj,rfl⟩)⟩

/-- Every coordinate of x is a nondegenerate edge. Every finite restriction
still agrees with that of a different edge supported on just those cells. -/
theorem infinite_tuple :
    ∃ x : simplex U (model U) 1,
      (∀ j, (res U (attach U j) 1).hom x = edge j) ∧
      ∀ s : Finset (vectors U), ∃ y : simplex U (model U) 1,
        (res U (Mapping.inc U s) 1).hom y = (res U (Mapping.inc U s) 1).hom x ∧
        y ≠ x ∧ ∀ j, j ∉ s → (res U (attach U j) 1).hom y = 0 := by
  obtain ⟨x,hx,_⟩ := cell_glue U U 1 edge
  refine ⟨x,hx,fun s => ?_⟩
  obtain ⟨y,hy,_⟩ := cell_glue U U 1 (fun j => if j ∈ s then edge j else 0)
  refine ⟨y,(agree_iff U U s 1 y x).mpr ?_,?_,?_⟩
  · intro j
    rw [hy,hx,if_pos j.property]
  · intro h
    obtain ⟨j,hj⟩ := outside s
    have e := hy j
    rw [h,hx,if_neg hj] at e
    exact nondegenerate j ⟨0,(map_zero _).trans e.symm⟩
  · intro j hj
    rw [hy,if_neg hj]

/-- In the other variable the incoming nondegenerate edge from a bounded
source really does factor through a finite stage. -/
theorem opposite_direction :
    ∃ s, ∃ y : simplex ((stages U).obj s) SignedSpan.Rational.line 1,
      ((FiberCone.push ℚ SignedSpan.Rational.line (Mapping.inc U s)).app (op ⦋1⦌)).hom y =
        Mapping.Rational.unitEdge :=
  Mapping.Rational.positive.1

end GLCFoundations.FieldStages.Outgoing.Rational
