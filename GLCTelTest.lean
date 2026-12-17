import GLCTelRestriction

/-! On rational lines multiply by j + 2 at step j. Test both entries of the difference map and the degree minus one component of every track. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex
variable (f)

namespace Test
open SignedSpan.Rational (line value)
abbrev lines (_ : ℕ) : Ch ℚ := line
def maps (j : ℕ) : lines j ⟶ lines (j+1) := ((j : ℚ)+2) • 𝟙 line
def proj (j : ℕ) : sum lines ⟶ line :=
  Sigma.desc (f := family lines) (fun i => if i.down = j then 𝟙 line else 0)

theorem entry (i j : ℕ) :
    inc lines i ≫ proj j = if i = j then 𝟙 line else 0 := by
  rw [inc,inj,proj,Sigma.ι_desc]

theorem signs (j : ℕ) :
    value (inc lines j ≫ diff maps ≫ proj j) = 1 ∧
    value (inc lines j ≫ diff maps ≫ proj (j+1)) = -((j : ℚ) + 2) := by
  rw [← Category.assoc,← Category.assoc,diff,Preadditive.comp_sub,Category.comp_id,
    step,Preadditive.sub_comp,Preadditive.sub_comp,Category.assoc,Category.assoc,
    entry,entry,entry,entry]
  simp [SignedSpan.Rational.value,maps,Linear.comp_smul,Linear.smul_comp]

def coeff (j : ℕ) (s : (mappingModule ℚ line (telescope maps)) _⦋1⦌) : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  let y := ((simplexRead ℚ line (telescope maps) 1).hom s).v 0 (-1) (by decide)
  let p := (mappingCone.fst (diff maps)).1.v (-1) 0 (by decide)
  (e.inv ≫ (y ≫ p) ≫ (proj j).f 0 ≫ e.hom).hom (1 : ℚ)

theorem trace (j : ℕ) : coeff j (actualTrack maps j) = -1 := by
  unfold coeff
  dsimp only
  have e : (inc lines j).f 0 ≫ (proj j).f 0 = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f,entry,if_pos rfl,id_f]
  erw [normalized_component maps j 0,Preadditive.neg_comp,← Category.assoc _ ((proj j).f 0),e]
  rw [Preadditive.comp_neg,Category.comp_id]
  rfl

theorem moving (j : ℕ) : ¬ ∃ x, (sHom line (telescope maps)).σ 0 x = actualTrack maps j := by
  rintro ⟨x,e⟩
  have h := trace j
  rw [← e] at h
  have z : (simplexRead ℚ line (telescope maps) 1).hom ((sHom line (telescope maps)).σ 0 x) = 0 :=
    simplexRead_degenerate ℚ _ _ (n := 0) 0 _
  unfold coeff at h
  dsimp only at h
  erw [z,HomComplex.Cochain.zero_v,zero_comp,zero_comp,comp_zero] at h
  norm_num at h

theorem increasing :
    IsColimitVertex (sequence maps) (cocone maps) ∧
    ∀ j, value (inc lines j ≫ diff maps ≫ proj j) = 1 ∧
      value (inc lines j ≫ diff maps ≫ proj (j+1)) = -((j : ℚ) + 2) ∧
      coeff j (actualTrack maps j) = -1 ∧
      ¬ ∃ x, (sHom line (telescope maps)).σ 0 x = actualTrack maps j :=
  ⟨colimit maps,fun j => ⟨(signs j).1,(signs j).2,trace j,moving j⟩⟩
end Test

end GLCFoundations.FieldStages.Weights.Telescope
