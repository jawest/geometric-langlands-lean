import GLCMappingHZero
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Kan fillers for simplicial modules

Correct faces below the missing index in ascending order, then those
above it in descending order. Restriction along a repeated vertex
preserves every previously matched face away from the two adjacent
indices. This gives a filler for every horn of the underlying simplicial
set, in particular for the simplicial mapping modules.
-/

open CategoryTheory Simplicial Opposite
set_option warningAsError true

noncomputable section
universe u v

namespace GLCFoundations.SimplicialModule

variable {R : Type u} [CommRing R] (X : SimplicialObject (ModuleCat.{u} R))
  {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 2) → X _⦋n⦌)

/-- Forget the module structure degree by degree. -/
abbrev underlying : SSet.{u} := X ⋙ forget (ModuleCat R)

/-- The prescribed faces agree on common restrictions. The value at
the missing index is immaterial. -/
def Compatible : Prop :=
  ∀ (r j : Fin (n + 2)), r ≠ k → j ≠ k →
    ∀ (a b : ⦋n⦌ ⟶ ⦋n⦌), a ≫ SimplexCategory.δ r = b ≫ SimplexCategory.δ j →
      (X.map a.op).hom (x r) = (X.map b.op).hom (x j)

open SimplexCategory in
private theorem avoid {i : Fin (n + 1)} {r j : Fin (n + 2)}
    (hr : r = i.castSucc ∨ r = i.succ) (hj : j ≠ i.castSucc) (hj' : j ≠ i.succ) :
    ∃ b : ⦋n⦌ ⟶ ⦋n⦌, (δ j ≫ σ i) ≫ δ r = b ≫ δ j := by
  apply eq_comp_δ_of_not_surjective'
  intro a
  change r.succAbove (i.predAbove (j.succAbove a)) ≠ j
  by_cases e : j.succAbove a = r
  · rw [e]
    rcases hr with rfl | rfl
    · rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]
      exact hj'.symm
    · rw [Fin.predAbove_succ_self, Fin.succAbove_succ_self]
      exact hj.symm
  · rcases hr with rfl | rfl
    · rw [Fin.succAbove_predAbove e]
      exact Fin.succAbove_ne _ _
    · rw [Fin.succ_succAbove_predAbove e]
      exact Fin.succAbove_ne _ _

private def correct (i : Fin (n + 1)) (r : Fin (n + 2)) (y : X _⦋n+1⦌) : X _⦋n+1⦌ :=
  y + (X.σ i).hom (x r - (X.δ r).hom y)

private theorem corrected (i : Fin (n + 1)) (r : Fin (n + 2)) (y : X _⦋n+1⦌)
    (hr : r = i.castSucc ∨ r = i.succ) :
    (X.δ r).hom (correct X x i r y) = x r := by
  have he : X.σ i ≫ X.δ r = 𝟙 _ := hr.elim (X.δ_comp_σ_self' (i := i))
    (X.δ_comp_σ_succ' (i := i))
  rw [correct, map_add, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, he,
    ModuleCat.hom_id, LinearMap.id_apply, add_sub_cancel]

private theorem preserved (hx : Compatible X k x) (i : Fin (n + 1)) (r j : Fin (n + 2))
    (y : X _⦋n+1⦌) (hr : r = i.castSucc ∨ r = i.succ) (hrk : r ≠ k) (hjk : j ≠ k)
    (hj : j ≠ i.castSucc) (hj' : j ≠ i.succ) (hy : (X.δ j).hom y = x j) :
    (X.δ j).hom (correct X x i r y) = x j := by
  obtain ⟨b, hb⟩ := avoid hr hj hj'
  let a := SimplexCategory.δ j ≫ SimplexCategory.σ i
  have he : X.δ r ≫ X.map a.op = X.δ j ≫ X.map b.op := by
    unfold SimplicialObject.δ a
    rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, hb]
  have hz : (X.map a.op).hom (x r - (X.δ r).hom y) = 0 := by
    rw [map_sub, hx r j hrk hjk a b hb, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      he, ModuleCat.hom_comp, LinearMap.comp_apply, hy, sub_self]
  have ha : X.σ i ≫ X.δ j = X.map a.op := (X.map_comp _ _).symm
  rw [correct, map_add, hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ha, hz, add_zero]

private def lower : ℕ → X _⦋n+1⦌
  | 0 => 0
  | m+1 =>
    if hm : m < k.val then
      let i : Fin (n+1) := ⟨m, by omega⟩
      correct X x i i.castSucc (lower m)
    else lower m

private theorem lower_spec (hx : Compatible X k x) (m : ℕ) (hm : m ≤ k.val) :
    ∀ j : Fin (n+2), j.val < m → (X.δ j).hom (lower X k x m) = x j := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    rw [lower, dif_pos (show m < k.val by omega)]
    let i : Fin (n+1) := ⟨m, by omega⟩
    by_cases he : j = i.castSucc
    · rw [he]
      exact corrected X x i _ _ (Or.inl rfl)
    · have hi : i.castSucc.val = m := rfl
      have hi' : i.succ.val = m + 1 := rfl
      exact preserved X k x hx i i.castSucc j _ (Or.inl rfl) (by omega)
        (by omega) he (by omega) (ih (by omega) j (by omega))

private def upper : ℕ → X _⦋n+1⦌
  | 0 => lower X k x k.val
  | m+1 =>
    if hm : m + k.val < n+1 then
      let i : Fin (n+1) := ⟨n - m, by omega⟩
      correct X x i i.succ (upper m)
    else upper m

private theorem upper_spec (hx : Compatible X k x) (m : ℕ) (hm : m + k.val ≤ n+1) :
    ∀ j : Fin (n+2), j < k ∨ n+1 < j.val + m → (X.δ j).hom (upper X k x m) = x j := by
  induction m with
  | zero =>
    intro j hj
    exact lower_spec X k x hx k.val le_rfl j (by omega)
  | succ m ih =>
    intro j hj
    rw [upper, dif_pos (show m + k.val < n+1 by omega)]
    let i : Fin (n+1) := ⟨n - m, by omega⟩
    by_cases he : j = i.succ
    · rw [he]
      exact corrected X x i _ _ (Or.inr rfl)
    · have hi : i.castSucc.val = n - m := rfl
      have hi' : i.succ.val = n - m + 1 := rfl
      exact preserved X k x hx i i.succ j _ (Or.inr rfl) (by omega)
        (by omega) (by omega) he (ih (by omega) j (by omega))

/-- Start at zero and correct exactly the n+1 prescribed faces. -/
def fill : X _⦋n+1⦌ := upper X k x (n+1 - k.val)

theorem fill_face (hx : Compatible X k x) (j : Fin (n+2)) (hj : j ≠ k) :
    (X.δ j).hom (fill X k x) = x j :=
  upper_spec X k x hx _ (by omega) j (by omega)

variable (a : (Λ[n+1, k] : SSet.{u}) ⟶ underlying X)

/-- Read the faces of the horn, using zero for the omitted face. -/
def hornFaces (j : Fin (n + 2)) : X _⦋n⦌ :=
  if h : j ≠ k then a.app _ (SSet.horn.face k j h) else 0

private theorem face_val (j : Fin (n + 2)) (hj : j ≠ k) :
    (SSet.horn.face.{u} k j hj).val =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) :=
  SSet.stdSimplex.yonedaEquiv_map (SimplexCategory.δ j)

theorem hornFaces_compatible : Compatible X k (hornFaces X k a) := by
  intro i j hi hj f g e
  have he : (Λ[n+1, k] : SSet.{u}).map f.op (SSet.horn.face k i hi) =
      (Λ[n+1, k] : SSet.{u}).map g.op (SSet.horn.face k j hj) := by
    apply Subtype.ext
    change (Δ[n+1] : SSet.{u}).map f.op (SSet.horn.face k i hi).val =
      (Δ[n+1] : SSet.{u}).map g.op (SSet.horn.face k j hj).val
    rw [face_val, face_val]
    exact congrArg SSet.stdSimplex.objEquiv.symm e
  rw [hornFaces, hornFaces, dif_pos hi, dif_pos hj]
  exact (congrFun (a.naturality f.op) (SSet.horn.face k i hi)).symm.trans
    ((congrArg (a.app _) he).trans (congrFun (a.naturality g.op) (SSet.horn.face k j hj)))

/-- The standard simplex extending the given horn map. -/
def extension : Δ[n+1] ⟶ underlying X :=
  SSet.yonedaEquiv.symm (fill X k (hornFaces X k a))

theorem extension_restrict : Λ[n+1, k].ι ≫ extension X k a = a := by
  apply SSet.horn.hom_ext
  intro j hj
  change (extension X k a).app _ (SSet.horn.face k j hj).val = _
  rw [face_val]
  exact (fill_face X k _ (hornFaces_compatible X k a) j hj).trans (dif_pos hj)

open SSet.modelCategoryQuillen in
/-- The underlying simplicial set of any simplicial module is Kan. -/
theorem kan : SSet.KanComplex (underlying X) := by
  rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, fibration_iff]
  intro U V f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨m, ⟨i⟩⟩ := hf
  constructor
  intro b g sq
  exact CommSq.HasLift.mk' ⟨extension _ i b, extension_restrict _ i b,
    Limits.terminalIsTerminal.hom_ext _ _⟩

/-- Recover the prescribed faces when a horn is given by restricting
an existing simplex. The filler need not recover the whole simplex. -/
theorem hornFaces_restrict (y : X _⦋n+1⦌) (j : Fin (n+2)) (hj : j ≠ k) :
    hornFaces X k (Λ[n+1, k].ι ≫ SSet.yonedaEquiv.symm y) j = (X.δ j).hom y := by
  rw [hornFaces, dif_pos hj]
  change ((SSet.yonedaEquiv (X := underlying X) (n := ⦋n+1⦌)).symm y).app _
    (SSet.horn.face k j hj).val = _
  rw [face_val]
  rfl

/-- For an outer two-horn the descending sweep first repeats the end of
edge 2, then corrects edge 1. Its new edge is the difference of edges
1 and 2 plus a degenerate edge. -/
theorem outerZeroFace (z : Fin 3 → X _⦋1⦌) :
    (X.δ 0).hom (fill X (0 : Fin 3) z) =
      (X.σ 0).hom ((X.δ 0).hom (z 2)) + (z 1 - z 2) := by
  have he : fill X (0 : Fin 3) z =
      (X.σ 1).hom (z 2) + (X.σ 0).hom (z 1 - (X.δ 1).hom ((X.σ 1).hom (z 2))) := by
    change correct X z 0 1 (correct X z 1 2 0) = _
    rw [correct, correct, map_zero, sub_zero, zero_add]
  have h₁ : (X.δ 1).hom ((X.σ 1).hom (z 2)) = z 2 :=
    congrArg (fun f => ModuleCat.Hom.hom f (z 2)) (X.δ_comp_σ_self (i := (1 : Fin 2)))
  have h₀ : (X.δ 0).hom ((X.σ 1).hom (z 2)) = (X.σ 0).hom ((X.δ 0).hom (z 2)) :=
    congrArg (fun f => ModuleCat.Hom.hom f (z 2))
      (X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide))
  rw [he, h₁, map_add, h₀]
  exact congrArg (_ + ·) (congrArg (fun f => ModuleCat.Hom.hom f (z 1 - z 2))
    (X.δ_comp_σ_self (i := (0 : Fin 2))))

end GLCFoundations.SimplicialModule

namespace GLCFoundations

/-- The existing inverse Dold–Kan mapping modules are Kan after forgetting
to simplicial sets. -/
theorem mappingModule_kan {A : Type v} [Category.{u} A] [Preadditive A]
    (k : Type u) [Field k] [Linear k A] (E F : CochainComplex A ℤ) :
    SSet.KanComplex (SimplicialModule.underlying (mappingModule k E F)) :=
  SimplicialModule.kan _

end GLCFoundations
