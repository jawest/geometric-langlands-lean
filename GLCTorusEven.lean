import GLCTorusSupport

/-! # The normalized invariant total complex is concentrated in even degrees -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
open GLCTorusFrame GLCTorusAtlas
variable (k : Type u) [Field k] {n p q : ℕ}

abbrev N := normalized (constantNerve k)

def readCell (p q : ℕ) : Cell (N k) p q →ₗ[k] InvPiece k p q :=
  (((split (constantNerve k)).i.f p).f q).hom

def writeCell (p q : ℕ) : InvPiece k p q →ₗ[k] Cell (N k) p q :=
  (((split (constantNerve k)).r.f p).f q).hom

theorem write_read (x : Cell (N k) p q) : writeCell k p q (readCell k p q x) = x :=
  congrArg (fun t : N k ⟶ N k => ((t.f p).f q).hom x) (split (constantNerve k)).ir

theorem read_killed (x : Cell (N k) (p+1) q) (i : Fin (p+1)) :
    constantPull k (deleteMap i) q (readCell k (p+1) q x) = 0 := by
  let a := (split (constantNerve k)).i.f (p+1)
  have e := (fixed_factor (X := constantNerve k) (n := p) a).mp ⟨𝟙 _, id_comp _⟩ i
  exact congrArg (fun t => ModuleCat.Hom.hom (HomologicalComplex.Hom.f t q) x) e

theorem only_diagonal (x : Cell (N k) p q) (h : p ≠ q) : x = 0 := by
  have e : readCell k p q x = 0 := by
    rcases lt_or_gt_of_ne h with l|l
    · exact high_zero k l _
    cases p with
    | zero => omega
    | succ p => exact low_zero k l _ (read_killed k x)
  rw [← write_read k x, e, map_zero]

theorem odd_zero (x : (invariantTotal k).X (2*n+1)) : x = 0 := by
  apply Subtype.ext
  funext p q
  by_cases h : p = q
  · exact x.property p q (by omega)
  · exact only_diagonal k _ h

theorem invariant_d (i j : ℕ) : (invariantTotal k).d i j = 0 := by
  by_cases h : i+1 = j
  · subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨n, e | e⟩ : ∃ n, i = 2*n ∨ i = 2*n+1 := ⟨i/2, by omega⟩
    · subst i; exact odd_zero k _
    · subst i; rw [odd_zero k x, map_zero]; rfl
  · exact (invariantTotal k).shape i j h

def termToCohomology (n : ℕ) :
    (invariantTotal k).X n ≅ (invariantTotal k).homology n :=
  ((invariantTotal k).iCyclesIso n _ rfl (invariant_d k _ _)).symm ≪≫
    (invariantTotal k).isoHomologyπ _ n rfl (invariant_d k _ _)

def termToLaurent [CharZero k] (n : ℕ) :
    (invariantTotal k).X n ≅ (laurentTotal k).homology n :=
  termToCohomology k n ≪≫ cohomologyIso k n

theorem laurent_odd_zero [CharZero k] (x : (laurentTotal k).homology (2*n+1)) : x = 0 := by
  let e := termToLaurent k (2*n+1)
  have h := odd_zero k (e.inv.hom x)
  have g := congrArg e.hom.hom h
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id,
    LinearMap.id_apply, map_zero] at g
  exact g

end
end GLCTorusTotal
