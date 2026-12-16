import GLCMappingKan

/-!
# Acyclic Moore chains give fillers for all simplicial boundaries

First fill the zeroth horn. The remaining discrepancy is a Moore cycle,
so exactness supplies a correction leaving every other face unchanged.
The terminal map therefore lifts against the generating cofibrations.
-/

open CategoryTheory Limits Simplicial Opposite
open SSet
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.SimplicialModule.Boundary

variable {n : ℕ}

/-- The face indexed by j, as a simplex of the boundary. -/
def face (j : Fin (n + 2)) : (∂Δ[n + 1] : SSet.{u}) _⦋n⦌ :=
  yonedaEquiv (Subpresheaf.lift (stdSimplex.δ j) (by
    rw [boundary_eq_iSup]
    exact le_trans (by simp : _ ≤ stdSimplex.face {j}ᶜ) (le_iSup (fun l : Fin (n + 2) => stdSimplex.face.{u} {l}ᶜ) j)))

theorem face_val (j : Fin (n + 2)) : (face.{u} j).val =
    stdSimplex.objEquiv.symm (SimplexCategory.δ j) :=
  stdSimplex.yonedaEquiv_map (SimplexCategory.δ j)

theorem hom_ext {S : SSet.{u}} (a b : (∂Δ[n + 1] : SSet) ⟶ S)
    (h : ∀ j, a.app _ (face j) = b.app _ (face j)) : a = b := by
  rw [← Subpresheaf.equalizer_eq_iff]
  apply le_antisymm (Subpresheaf.equalizer_le a b)
  simp only [boundary_eq_iSup, iSup_le_iff,
    ← stdSimplex.ofSimplex_yonedaEquiv_δ, Subcomplex.ofSimplex_le_iff]
  intro j
  exact (Subpresheaf.mem_equalizer_iff a b (face j)).2 (h j)

variable {k : Type u} [Field k] (X : SimplicialObject (ModuleCat.{u} k))
    (a : (∂Δ[n + 1] : SSet) ⟶ underlying X)

def faces (j : Fin (n + 2)) : X _⦋n⦌ := a.app _ (face j)

private theorem overlap {m : ℕ} (i j : Fin (n + 2)) (f g : ⦋m⦌ ⟶ ⦋n⦌)
    (e : f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j) :
    (X.map f.op).hom (faces X a i) = (X.map g.op).hom (faces X a j) := by
  have he : (∂Δ[n + 1] : SSet.{u}).map f.op (face i) =
      (∂Δ[n + 1] : SSet.{u}).map g.op (face j) := by
    apply Subtype.ext
    change (Δ[n + 1] : SSet.{u}).map f.op (face i).val =
      (Δ[n + 1] : SSet.{u}).map g.op (face j).val
    rw [face_val, face_val]
    exact congrArg stdSimplex.objEquiv.symm e
  exact (congrFun (a.naturality f.op) (face i)).symm.trans
    ((congrArg (a.app _) he).trans (congrFun (a.naturality g.op) (face j)))

private abbrev start := fill X (0 : Fin (n + 2)) (faces X a)

private theorem start_face (j : Fin (n + 1)) :
    (X.δ j.succ).hom (start X a) = faces X a j.succ :=
  fill_face X _ _ (fun i j _ _ => overlap X a i j) j.succ j.succ_ne_zero

private theorem defect_closed {m : ℕ}
    (b : (∂Δ[m + 2] : SSet) ⟶ underlying X) (j : Fin (m + 2)) :
    (X.δ j).hom (faces X b 0 - (X.δ 0).hom (start X b)) = 0 := by
  have e : (X.δ j).hom (faces X b 0) = (X.δ 0).hom (faces X b j.succ) := by
    apply overlap X b 0 j.succ (SimplexCategory.δ j) (SimplexCategory.δ 0)
    simpa only [Fin.castSucc_zero] using (SimplexCategory.δ_comp_δ (Fin.zero_le j)).symm
  have t := (underlying X).δ_comp_δ_apply (Fin.zero_le j) (start X b)
  rw [Fin.castSucc_zero] at t
  change (X.δ 0).hom ((X.δ j.succ).hom (start X b)) =
    (X.δ j).hom ((X.δ 0).hom (start X b)) at t
  rw [map_sub, e, ← t, start_face, sub_self]

theorem extend_succ (h : (Abelian.DoldKan.N.obj X).Acyclic) :
    ∃ l : Δ[n + 1] ⟶ underlying X, ∂Δ[n + 1].ι ≫ l = a := by
  obtain ⟨z, hz, hpos⟩ := Moore.fill_cycle X h n
    (faces X a 0 - (X.δ 0).hom (start X a)) (by
      rintro m rfl j
      exact defect_closed X a j)
  refine ⟨yonedaEquiv.symm (z + start X a), ?_⟩
  apply hom_ext
  intro j
  change ((yonedaEquiv (X := underlying X) (n := ⦋n + 1⦌)).symm
    (z + start X a)).app _ (face j).val = _
  rw [face_val]
  change (X.δ j).hom (z + start X a) = faces X a j
  rw [map_add]
  cases j using Fin.cases with
  | zero => rw [hz, sub_add_cancel]
  | succ i => rw [hpos, zero_add, start_face]

theorem extend (h : (Abelian.DoldKan.N.obj X).Acyclic)
    (m : ℕ) (b : (∂Δ[m] : SSet) ⟶ underlying X) :
    ∃ l : Δ[m] ⟶ underlying X, ∂Δ[m].ι ≫ l = b := by
  cases m with
  | succ m => exact extend_succ X b h
  | zero =>
    refine ⟨yonedaEquiv.symm (0 : X _⦋0⦌), ?_⟩
    ext j x
    exact False.elim (x.property (fun y => ⟨0, by apply Fin.ext; omega⟩))

/-- Lifting against all the generators I of the simplicial cofibrations. -/
theorem terminal_rlp (h : (Abelian.DoldKan.N.obj X).Acyclic) :
    SSet.modelCategoryQuillen.I.rlp (terminal.from (underlying X)) := by
  intro A B f hf
  obtain ⟨m⟩ := hf
  constructor
  intro b g sq
  obtain ⟨l, hl⟩ := extend _ h m b
  exact CommSq.HasLift.mk' ⟨l, hl, terminalIsTerminal.hom_ext _ _⟩

end GLCFoundations.SimplicialModule.Boundary
