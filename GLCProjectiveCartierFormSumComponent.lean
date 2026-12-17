import GLCProjectiveCartierFormSumMatrix

/-! The i-th diagonal component on the actual summands. Its nonvanishing
at i = 1 is visible on the zero chart, even though O(−1) has no
nonzero global sections. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.FormSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "F₀" => upstairs k p 1
local notation "F₁" => upstairs k p X
attribute [local instance] exists_biproduct PowerSum.exists_biproduct

private theorem identity_ne (z : ℤ) : 𝟙 (Equalizer.sheaf k z) ≠ 0 := by
  intro h
  have e : Equalizer.left k z = 0 := by
    rw [← Category.id_comp (Equalizer.left k z), h, Limits.zero_comp]
  let f := chartMap k Side.zero
  have hv : f ⁻¹ᵁ f.opensRange = ⊤ := by
    ext x
    exact iff_of_true ⟨x, rfl⟩ trivial
  have allZero : ∀ x : (Twist.chartLine k).val.obj (op (f ⁻¹ᵁ f.opensRange)), x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := (Charts.left_bijective k z f.opensRange le_rfl).2 x
    rw [e] at hy
    exact hy.symm
  rw [hv] at allZero
  have t := allZero ((Overlap.chart k[X]).symm 1)
  exact (one_ne_zero : (1 : k[X]) ≠ 0) ((Overlap.chart k[X]).symm.injective
    (t.trans (map_zero _).symm))

omit [NeZero p] in
theorem first_ne (i : Fin p) (hi : i.val = 1) : entry k p i ≠ 0 := by
  have hn : i.val ≠ 0 := by omega
  rw [entry, dif_neg hn, hi, one_smul]
  intro h
  have e := congrArg (fun f : PowerSum.line k p i ⟶ line k p i =>
    f ≫ eqToHom (congrArg (Equalizer.sheaf k) (weight_eq p i hn).symm)) h
  dsimp only at e
  rw [eqToHom_trans, eqToHom_refl, Limits.zero_comp] at e
  exact identity_ne k (PowerSum.weight p i) e

variable [CharP k p]

theorem resonant_column :
    biproduct.ι (PowerSum.line k p) 0 ≫ (source k p).inv ≫ Global.pushD k p = 0 := by
  rw [differential_column, entry, dif_pos (show (0 : Fin p).val = 0 from rfl), Limits.zero_comp]

theorem component (i : Fin p) :
    biproduct.ι (PowerSum.line k p) i ≫ (source k p).inv ≫ Global.pushD k p ≫
      (splitting k p).hom ≫ biproduct.π (line k p) i = entry k p i := by
  rw [← Category.assoc (Global.pushD k p), ← Category.assoc (source k p).inv,
    differential_matrix, ← Category.assoc, biproduct.ι_map, Category.assoc,
    biproduct.ι_π_self, Category.comp_id]

end
end GLC1.ProjectiveLine.Cartier.FormSum
