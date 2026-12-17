import GLCTorusEven

/-! # Ordered determinant coordinates for the even cohomology groups -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
open GLCTorusFrame GLCTorusAtlas
variable (k : Type u) [Field k] {n p q : ℕ}

def top (n : ℕ) : InvPiece k n n := exteriorPower.ιMulti k n (Pi.basisFun k (Fin n))

def det (n : ℕ) : InvPiece k n n →ₗ[k] k :=
  exteriorPower.alternatingMapLinearEquiv (volume k n)

theorem det_top (n : ℕ) : det k n (top k n) = 1 := by
  rw [det, top, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, volume_basis]

theorem top_ext (x : InvPiece k n n) : det k n x • top k n = x := by
  let F := (LinearMap.toSpanSingleton k _ (top k n)).comp (det k n)
  have h : F = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply Basis.ext_alternating (Pi.basisFun k (Fin n))
    intro v hv
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    change F (exteriorPower.ιMulti k n (Pi.basisFun k (Fin n) ∘ e)) =
      exteriorPower.ιMulti k n (Pi.basisFun k (Fin n) ∘ e)
    have he : F (top k n) = top k n := by
      change det k n (top k n) • top k n = _
      rw [det_top, one_smul]
    rw [AlternatingMap.map_perm]
    change F (Equiv.Perm.sign e • top k n) = _
    rw [LinearMap.map_smul_of_tower, he]
    rfl
  exact DFunLike.congr_fun h x

def isolate (n : ℕ) : constantComplex k n ⟶ constantComplex k n :=
  CochainComplex.ofHom (invariants k n) (fun _ => 0) (by simp)
    (invariants k n) (fun _ => 0) (by simp)
    (fun q => if n = q then 𝟙 _ else 0) (by simp)

theorem read_write (x : InvPiece k n n) : readCell k n n (writeCell k n n x) = x := by
  have e : isolate k n ≫ projector (constantNerve k) n = isolate k n := by
    cases n with
    | zero =>
      change isolate k 0 ≫ 𝟙 _ = isolate k 0
      rw [comp_id]
    | succ n =>
      apply (fixed_iff (X := constantNerve k) (n := n) _).mpr
      intro i
      apply HomologicalComplex.hom_ext
      intro q
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply]
      change (if n+1 = q then 𝟙 _ else 0) ≫ (invariantPull k (deleteMap i)).f q = 0
      by_cases h : n+1 = q
      · subst q
        exact ModuleCat.hom_ext (LinearMap.ext fun _ => high_zero k (Nat.lt_succ_self n) _)
      · rw [if_neg h, zero_comp]
  change isolate k n ≫ (project (constantNerve k)).f n = isolate k n at e
  have a : (isolate k n).f n = 𝟙 _ := by
    change (if n = n then 𝟙 _ else 0) = 𝟙 (invariants k n n)
    rw [if_pos rfl]
  rw [← (split (constantNerve k)).ri, HomologicalComplex.comp_f] at e
  have b := congrArg (fun t => HomologicalComplex.Hom.f t n) e
  dsimp only at b
  rw [HomologicalComplex.comp_f, a, id_comp, HomologicalComplex.comp_f] at b
  exact congrArg (fun t => ModuleCat.Hom.hom t x) b

def readTop (n : ℕ) : (invariantTotal k).X (2*n) →ₗ[k] InvPiece k n n where
  toFun x := readCell k n n (x.val n n)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

theorem readTop_injective (n : ℕ) : Function.Injective (readTop k n) := by
  intro x y e
  apply Subtype.ext
  funext p q
  by_cases h : p+q = 2*n
  · by_cases a : p = q
    · obtain ⟨hp, hq⟩ : p = n ∧ q = n := by omega
      subst p; subst q
      exact Function.LeftInverse.injective
        (show Function.LeftInverse (writeCell k n n) (readCell k n n) from write_read k) e
    · exact (only_diagonal k _ a).trans (only_diagonal k _ a).symm
  · exact (x.property p q h).trans (y.property p q h).symm

theorem readTop_surjective (n : ℕ) : Function.Surjective (readTop k n) := by
  intro x
  let a : Grid (N k) := Pi.single n (Pi.single n (writeCell k n n x))
  have h : On (2*n) a := by
    intro p q h
    by_cases e : p = n
    · subst p
      simp [a, Pi.single_eq_of_ne (show q ≠ n by omega)]
    · unfold a; rw [Pi.single_eq_of_ne e]
      rfl
  refine ⟨⟨a, h⟩, ?_⟩
  change readCell k n n (a n n) = x
  simp [a, read_write]

def topCoord (n : ℕ) : InvPiece k n n ≃ₗ[k] k :=
  LinearEquiv.ofBijective (det k n) (by
    constructor
    · intro x y h
      rw [← top_ext k x, ← top_ext k y, h]
    · intro c
      exact ⟨c • top k n, by rw [map_smul, det_top, smul_eq_mul, mul_one]⟩)

def evenCoord (n : ℕ) : (invariantTotal k).X (2*n) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (readTop k n) ⟨readTop_injective k n, readTop_surjective k n⟩).trans
    (topCoord k n)

def laurentCoord [CharZero k] (n : ℕ) : (laurentTotal k).homology (2*n) ≃ₗ[k] k :=
  (termToLaurent k (2*n)).symm.toLinearEquiv.trans (evenCoord k n)

end
end GLCTorusTotal
