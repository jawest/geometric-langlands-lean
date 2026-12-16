import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Two composable sides and a third incoming side in a Kan complex

First fill an inner horn, then use its diagonal in the outer horn.
-/

open CategoryTheory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.KanSquare

variable {S : SSet.{u}} {k j : Fin 3}

private abbrev Avoid {n : SimplexCategoryᵒᵖ} (z : (Λ[2, k] : SSet.{u}).obj n) (i : Fin 3) :=
  ∀ l, (SSet.stdSimplex.objEquiv z.val).toOrderHom l ≠ i

private theorem eitherFace (hj : (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1))
    {n : SimplexCategoryᵒᵖ} (z : (Λ[2, k] : SSet.{u}).obj n) :
    Avoid z 0 ∨ Avoid z j := by
  by_cases h : Avoid z 0
  · exact Or.inl h
  right
  intro l hl
  apply z.property
  apply Set.eq_univ_of_forall
  intro i
  have key (m : Fin 3) : m = 0 ∨ m = j ∨ m = k := by omega
  rcases key i with rfl|rfl|rfl
  · exact Or.inl (Classical.byContradiction fun hn => h (fun m hm => hn ⟨m, hm⟩))
  · exact Or.inl ⟨l, hl⟩
  · exact Or.inr rfl

private def project {n : SimplexCategoryᵒᵖ} (z : (Λ[2, k] : SSet.{u}).obj n) (r : Fin 2) :
    n.unop ⟶ ⦋1⦌ :=
  SSet.stdSimplex.objEquiv z.val ≫ SimplexCategory.σ r

private theorem agree (hj : (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1))
    (a b : S _⦋1⦌) (h : S.δ (if k = 1 then 1 else 0) a = S.δ 0 b)
    {n : SimplexCategoryᵒᵖ} (z : (Λ[2, k] : SSet.{u}).obj n)
    (h₀ : Avoid z 0) (hⱼ : Avoid z j) :
    S.map (project z 0).op a = S.map (project z 1).op b := by
  let θ := SimplexCategory.const n.unop ⦋0⦌ 0
  have hc (l) : (SSet.stdSimplex.objEquiv z.val).toOrderHom l = k := by
    have key (i : Fin 3) (a : i ≠ 0) (b : i ≠ j) : i = k := by omega
    exact key _ (h₀ l) (hⱼ l)
  have h₁ : project z 0 = θ ≫ SimplexCategory.δ (if k = 1 then 1 else 0) := by
    ext l : 3
    change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
      ((SSet.stdSimplex.objEquiv z.val).toOrderHom l) = _
    rw [hc]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have h₂ : project z 1 = θ ≫ SimplexCategory.δ 0 := by
    ext l : 3
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SSet.stdSimplex.objEquiv z.val).toOrderHom l) = _
    rw [hc]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [h₁, h₂, op_comp, op_comp, FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply]
  exact congrArg (S.map θ.op) h

private def twoHorn (hj : (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1))
    (a b : S _⦋1⦌) (h : S.δ (if k = 1 then 1 else 0) a = S.δ 0 b) :
    (Λ[2, k] : SSet) ⟶ S where
  app _ z := if Avoid z 0 then S.map (project z 0).op a else S.map (project z 1).op b
  naturality n m f := by
    funext z
    let w := (Λ[2, k] : SSet.{u}).map f z
    have ht (r : Fin 2) (x : S _⦋1⦌) :
        S.map (project w r).op x = S.map f (S.map (project z r).op x) :=
      FunctorToTypes.map_comp_apply S (project z r).op f x
    change (if Avoid w 0 then _ else _) = S.map f (if Avoid z 0 then _ else _)
    by_cases hz : Avoid z 0
    · have hw : Avoid w 0 := fun l => hz (f.unop.toOrderHom l)
      rw [if_pos hz, if_pos hw]
      exact ht 0 a
    · rw [if_neg hz]
      split
      next hw =>
        have hⱼ : Avoid w j := fun l => ((eitherFace hj z).resolve_left hz) (f.unop.toOrderHom l)
        exact (agree hj a b h w hw hⱼ).trans (ht 1 b)
      next => exact ht 1 b

private theorem two [SSet.KanComplex S] (hj : (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1))
    (a b : S _⦋1⦌) (h : S.δ (if k = 1 then 1 else 0) a = S.δ 0 b) :
    ∃ t : S _⦋2⦌, S.δ 0 t = a ∧ S.δ j t = b := by
  obtain ⟨f, hf⟩ := SSet.KanComplex.hornFilling (twoHorn hj a b h)
  refine ⟨SSet.yonedaEquiv f, ?_, ?_⟩
  · let v := SSet.horn.face.{u} k 0 (show (0 : Fin 3) ≠ k by omega)
    have hv : Avoid v 0 := by
      intro l
      change (SimplexCategory.δ (0 : Fin 3)).toOrderHom l ≠ 0
      fin_cases l <;> decide
    have hp : project v 0 = 𝟙 ⦋1⦌ := by
      ext l : 3
      fin_cases l <;> rfl
    have he := congrFun (NatTrans.congr_app hf (op ⦋1⦌)) v
    refine (congrFun (f.naturality (SimplexCategory.δ (0 : Fin 3)).op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm.trans (he.symm.trans ?_)
    change (if Avoid v 0 then S.map (project v 0).op a else S.map (project v 1).op b) = a
    rw [if_pos hv, hp, op_id, FunctorToTypes.map_id_apply]
  · let v := SSet.horn.face.{u} k j (by omega)
    have hv : ¬ Avoid v 0 := by
      intro he
      apply he 0
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hp : project v 1 = 𝟙 ⦋1⦌ := by
      ext l : 3
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases l <;> rfl
    have he := congrFun (NatTrans.congr_app hf (op ⦋1⦌)) v
    refine (congrFun (f.naturality (SimplexCategory.δ j).op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm.trans (he.symm.trans ?_)
    change (if Avoid v 0 then _ else S.map (project v 1).op b) = b
    rw [if_neg hv, hp, op_id, FunctorToTypes.map_id_apply]

/-- Two faces on the first triangle and the final edge on the second.
The other outer side is free, and the diagonals coincide. -/
theorem fill [SSet.KanComplex S] (x y z : S _⦋1⦌)
    (h : S.δ 1 y = S.δ 0 x) (h' : S.δ 0 z = S.δ 0 y) :
    ∃ a b : S _⦋2⦌, S.δ 2 a = x ∧ S.δ 0 a = y ∧ S.δ 0 b = z ∧ S.δ 1 a = S.δ 1 b := by
  obtain ⟨a, hy, hx⟩ := two (k := 1) (j := 2) (.inl ⟨rfl,rfl⟩) y x h
  have hd : S.δ 0 z = S.δ 0 (S.δ 1 a) := by
    rw [h', ← hy]
    exact (S.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) (by decide) a).symm
  obtain ⟨b, hz, hb⟩ := two (k := 2) (j := 1) (.inr ⟨rfl,rfl⟩) z (S.δ 1 a) hd
  exact ⟨a, b, hx, hy, hz, hb.symm⟩

section Flags

variable {n m : SimplexCategory}

private def rank (x y : n ⟶ ⦋1⦌) : n ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk {
    toFun i := ⟨(x.toOrderHom i).val + (y.toOrderHom i).val, by
      change _ < 3
      have hx : (x.toOrderHom i).val < 2 := (x.toOrderHom i).isLt
      have hy : (y.toOrderHom i).val < 2 := (y.toOrderHom i).isLt
      omega⟩
    monotone' _ _ h := Nat.add_le_add (x.toOrderHom.monotone h) (y.toOrderHom.monotone h) }

variable (a b : S _⦋2⦌) (hd : S.δ 1 a = S.δ 1 b)

/-- Evaluate on a flag in the square. The sum of the two bits is
the index in the triangle selected by their pointwise order. -/
def run (x y : n ⟶ ⦋1⦌) : S.obj (op n) :=
  if y.toOrderHom ≤ x.toOrderHom then S.map (rank x y).op a else S.map (rank x y).op b

private theorem eitherOrder (x y : n ⟶ ⦋1⦌) :
    y.toOrderHom ≤ x.toOrderHom ∨ x.toOrderHom ≤ y.toOrderHom := by
  by_contra! h
  obtain ⟨i, hi⟩ := not_forall.mp h.1
  obtain ⟨j, hj⟩ := not_forall.mp h.2
  have key (u v w : Fin 2) (h₁ : v ≤ w) (h₂ : ¬ v ≤ u) : ∀ t : Fin 2, t ≤ w := by
    intro t
    omega
  rcases le_total i j with hij | hji
  · exact hj (key _ _ _ (y.toOrderHom.monotone hij) hi _)
  · exact hi (key _ _ _ (x.toOrderHom.monotone hji) hj _)

include hd

private theorem right (x y : n ⟶ ⦋1⦌) (h : x.toOrderHom ≤ y.toOrderHom) :
    run a b x y = S.map (rank x y).op b := by
  unfold run
  split
  next h' =>
    have hxy := le_antisymm h h'
    have he : rank x y = x ≫ SimplexCategory.δ 1 := by
      ext l : 3
      apply Fin.ext
      change (x.toOrderHom l).val + (y.toOrderHom l).val =
        ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (x.toOrderHom l)).val
      rw [← hxy]
      generalize x.toOrderHom l = i
      fin_cases i <;> rfl
    rw [he, op_comp, FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply]
    exact congrArg (S.map x.op) hd
  next => rfl

theorem run_naturality (x y : n ⟶ ⦋1⦌) (θ : m ⟶ n) :
    run a b (θ ≫ x) (θ ≫ y) = S.map θ.op (run a b x y) := by
  rcases eitherOrder x y with h|h
  · have h' : (θ ≫ y).toOrderHom ≤ (θ ≫ x).toOrderHom := fun i => h (θ.toOrderHom i)
    rw [run, if_pos h', run, if_pos h]
    exact FunctorToTypes.map_comp_apply S (rank x y).op θ.op a
  · rw [right a b hd _ _ (fun i => h (θ.toOrderHom i)), right a b hd _ _ h]
    exact FunctorToTypes.map_comp_apply S (rank x y).op θ.op b

omit hd in
theorem run_one_left (y : n ⟶ ⦋1⦌) :
    run a b (SimplexCategory.const n _ 1) y = S.map y.op (S.δ 0 a) := by
  have he : rank (SimplexCategory.const n _ 1) y = y ≫ SimplexCategory.δ 0 := by
    ext l : 3
    apply Fin.ext
    change 1 + (y.toOrderHom l).val = ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (y.toOrderHom l)).val
    generalize y.toOrderHom l = i
    fin_cases i <;> rfl
  have h : y.toOrderHom ≤ (SimplexCategory.const n ⦋1⦌ 1).toOrderHom :=
    fun i => Fin.le_last (y.toOrderHom i)
  rw [run, if_pos h, he, op_comp, FunctorToTypes.map_comp_apply]
  rfl

theorem run_one_right (x : n ⟶ ⦋1⦌) :
    run a b x (SimplexCategory.const n _ 1) = S.map x.op (S.δ 0 b) := by
  have he : rank x (SimplexCategory.const n _ 1) = x ≫ SimplexCategory.δ 0 := by
    ext l : 3
    apply Fin.ext
    change (x.toOrderHom l).val + 1 = ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (x.toOrderHom l)).val
    generalize x.toOrderHom l = i
    fin_cases i <;> rfl
  rw [right a b hd _ _ (fun i => Fin.le_last (x.toOrderHom i)), he, op_comp,
    FunctorToTypes.map_comp_apply]
  rfl

omit hd in
theorem run_start_left :
    run a b (𝟙 ⦋1⦌) (SimplexCategory.const _ _ 0) = S.δ 2 a := by
  have he : rank (𝟙 ⦋1⦌) (SimplexCategory.const _ _ 0) = SimplexCategory.δ 2 := by
    ext l : 3
    fin_cases l <;> rfl
  have h : (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).toOrderHom ≤
      SimplexCategory.Hom.toOrderHom (𝟙 ⦋1⦌) := fun i => Fin.zero_le i
  rw [run, if_pos h, he]
  rfl

theorem run_start_right :
    run a b (SimplexCategory.const _ _ 0) (𝟙 ⦋1⦌) = S.δ 2 b := by
  have he : rank (SimplexCategory.const _ _ 0) (𝟙 ⦋1⦌) = SimplexCategory.δ 2 := by
    ext l : 3
    fin_cases l <;> rfl
  rw [right a b hd (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌) (fun i => Fin.zero_le i), he]
  rfl


/-- The two maximal flags of the square recover the input triangles. -/
theorem run_triangles :
    run a b (SimplexCategory.σ 1) (SimplexCategory.σ 0) = a ∧
    run a b (SimplexCategory.σ 0) (SimplexCategory.σ 1) = b := by
  have h : (SimplexCategory.σ (0 : Fin 2)).toOrderHom ≤
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom := by
    intro i
    fin_cases i <;> decide
  have h₁ : rank (SimplexCategory.σ 1) (SimplexCategory.σ 0) = 𝟙 ⦋2⦌ := by
    ext i : 3
    fin_cases i <;> rfl
  have h₂ : rank (SimplexCategory.σ 0) (SimplexCategory.σ 1) = 𝟙 ⦋2⦌ := by
    ext i : 3
    fin_cases i <;> rfl
  constructor
  · rw [run, if_pos h, h₁, op_id, CategoryTheory.Functor.map_id]
    rfl
  · rw [right a b hd _ _ h, h₂, op_id, CategoryTheory.Functor.map_id]
    rfl

end Flags
end GLCFoundations.KanSquare
