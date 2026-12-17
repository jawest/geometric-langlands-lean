import GLCIdemRank
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k}
open HomologicalComplex
namespace Rational

open CochainComplex HomComplex Preadditive
abbrev path := Ordinal.path (repeatMap projection) (Nat.le_succ 0)

/-- Read the third coordinate of the suspended summand. The head kills
the complementary line in cohomology but the track is visible here. -/
def trace (w : (sHom cube (tel projection)) _⦋1⦌) : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (V 3)
  let y := ((simplexRead ℚ cube (tel projection) 1).hom w).v 0 (-1) (by decide)
  let q := (mappingCone.fst (delta projection)).1.v (-1) 0 (by decide)
  (e.inv ≫ (y ≫ q) ≫ (fold (𝟙 cube)).f 0 ≫ e.hom).hom ![0,0,1] 2

theorem signed : trace path = -1 := by
  have e : (atIndex cube 0).f 0 ≫ (fold (𝟙 cube)).f 0 = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f,row_fold,id_f]
  unfold trace path
  dsimp only
  rw [Ordinal.path_adjacent]
  erw [normalized_component (repeatMap projection) 0 0,Preadditive.neg_comp,
    ← Category.assoc _ ((fold (𝟙 cube)).f 0),e]
  rw [Preadditive.comp_neg,Category.comp_id]
  rfl

theorem moving : ¬ ∃ x, (sHom cube (tel projection)).σ 0 x = path := by
  rintro ⟨x,e⟩
  have h := signed
  rw [← e] at h
  have z : (simplexRead ℚ cube (tel projection) 1).hom ((sHom cube (tel projection)).σ 0 x) = 0 :=
    simplexRead_degenerate ℚ _ _ (n := 0) 0 _
  unfold trace at h
  dsimp only at h
  erw [z,HomComplex.Cochain.zero_v,zero_comp,zero_comp,comp_zero] at h
  change (0 : ℚ) = -1 at h
  norm_num at h

theorem regression :
    (∃ z : (under (along ≫ diagram projection idempotent)) _⦋0⦌,
      IsColimitVertex (along ≫ diagram projection idempotent) z ∧
      z.tip = Right.point (tel projection) ∧
      ∀ i, z.cells.app _ (inclusion.app _ (generator i)) = triangleAt (repeatMap projection) i) ∧
    Module.finrank ℚ (LinearMap.range (take ≫ pad).hom) = 2 ∧
    Module.finrank ℚ ((tel projection).homology 0) = 2 ∧
    (∀ x : Fin 3 → ℚ, x ∈ LinearMap.range (take ≫ pad).hom → x ≠ 0 → onHead.hom x ≠ 0) ∧
    (∀ z : ℚ, onHead.hom ![0,0,z] = 0) ∧
    trace path = -1 ∧ ¬ ∃ x, (sHom cube (tel projection)).σ 0 x = path :=
  ⟨sequential projection idempotent,rank_two,dimension,survives_range,killed,signed,moving⟩

end Rational
end GLCFoundations.FieldStages.Weights.Telescope.Idem
