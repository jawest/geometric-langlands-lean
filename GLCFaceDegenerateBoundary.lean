import GLCFaceFullRepresentable

open CategoryTheory
open scoped BigOperators
namespace GLCFaceDegenerateBoundary
open GLCSimplexFaces GLCFaceDegenerateQuotient GLCFaceFullRepresentable
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

theorem face_of_degenerate_other {n : ℕ} {i : Faces}
    (j : Fin (n+1)) (g : SimplexCategory.mk n ⟶ i.obj) (k : Fin (n+2))
    (h₀ : k ≠ j.castSucc) (h₁ : k ≠ j.succ) :
    ¬ Mono (SimplexCategory.δ k ≫ SimplexCategory.σ j ≫ g) := by
  intro h
  have h' := SimplexCategory.mono_iff_injective.mp h
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq (Ne.symm h₀)
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq (Ne.symm h₁)
  have hx : (SimplexCategory.δ k ≫ SimplexCategory.σ j ≫ g).toOrderHom a =
      (SimplexCategory.δ k ≫ SimplexCategory.σ j ≫ g).toOrderHom b := by
    change g.toOrderHom (j.predAbove (k.succAbove a)) =
      g.toOrderHom (j.predAbove (k.succAbove b))
    simp only [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have hh := h' hx
  rw [hh, hb] at ha
  have hv := congrArg Fin.val ha
  simp only [Fin.val_succ, Fin.coe_castSucc] at hv
  omega

theorem projected_degenerate_boundary (n : ℕ) (i : Faces)
    (j : Fin (n+1)) (g : SimplexCategory.mk n ⟶ i.obj) (a : A) :
    project A (level n) i
      ((fullChains A i).d (n+1) n (Finsupp.single (SimplexCategory.σ j ≫ g) a)) = 0 := by
  classical
  rw [full_d_single, map_sum]
  let term (k : Fin (n+2)) :=
    project A (level n) i ((-1 : ℤ)^k.val •
      Finsupp.single (SimplexCategory.δ k ≫ SimplexCategory.σ j ≫ g) a)
  change ∑ k, term k = _
  have hn : j.castSucc ≠ j.succ := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.coe_castSucc, Fin.val_succ] at hh
    omega
  have hs : ∑ k, term k = ∑ k ∈ ({j.castSucc,j.succ} : Finset (Fin (n+2))), term k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    unfold term
    rw [map_zsmul, project_nonmonic_single A (level n) i _
      (face_of_degenerate_other j g k hk.1 hk.2), smul_zero]
  rw [hs, Finset.sum_pair hn]
  simp only [term, ← Category.assoc, SimplexCategory.δ_comp_σ_self,
    SimplexCategory.δ_comp_σ_succ, Category.id_comp, map_zsmul, Fin.coe_castSucc,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]

end
end GLCFaceDegenerateBoundary
