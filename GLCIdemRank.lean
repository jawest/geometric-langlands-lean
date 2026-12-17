import GLCIdemRational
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

theorem take_pad (x : Fin 2 → ℚ) : take.hom (pad.hom x) = x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom retract) x

theorem pad_inj : Function.Injective pad.hom :=
  Function.LeftInverse.injective (g := take.hom) take_pad

theorem image_eq : LinearMap.range (take ≫ pad).hom = LinearMap.range pad.hom := by
  rw [ModuleCat.hom_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr fun x => ⟨pad.hom x,take_pad x⟩)

theorem rank_two : Module.finrank ℚ (LinearMap.range (take ≫ pad).hom) = 2 := by
  rw [image_eq,LinearMap.finrank_range_of_inj pad_inj]
  exact (Module.finrank_pi (R := ℚ) (ι := Fin 2)).trans (Fintype.card_fin _)

theorem survives (x : Fin 2 → ℚ) (hx : x ≠ 0) :
    onHead.hom (pad.hom x) ≠ 0 := by
  intro e
  have g : codomain.inv.hom x = 0 := by
    rw [← projected]
    exact e
  exact hx (codomain.symm.toLinearEquiv.injective (g.trans (map_zero codomain.inv.hom).symm))

theorem survives_range (x : Fin 3 → ℚ) (h : x ∈ LinearMap.range (take ≫ pad).hom)
    (hx : x ≠ 0) : onHead.hom x ≠ 0 := by
  rw [image_eq] at h
  obtain ⟨z,rfl⟩ := h
  exact survives z (fun e => hx (e ▸ map_zero pad.hom))

theorem kernel (x : Fin 3 → ℚ) : onHead.hom x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  have e : onHead.hom x = 0 ↔ take.hom x = 0 := by
    have g : codomain.hom.hom (onHead.hom x) = take.hom x :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom head_eq) x
    rw [← g,← map_zero codomain.hom.hom]
    exact codomain.toLinearEquiv.injective.eq_iff.symm
  rw [e]
  constructor
  · intro a
    exact ⟨congrFun a 0,congrFun a 1⟩
  rintro ⟨h0,h1⟩
  funext i
  fin_cases i
  · exact h0
  exact h1

theorem killed (z : ℚ) : onHead.hom ![0,0,z] = 0 := (kernel _).mpr ⟨rfl,rfl⟩

theorem distinct_classes :
    onHead.hom ![1,0,0] ≠ onHead.hom ![0,1,0] := by
  intro e
  have h := congrArg codomain.hom.hom e
  rw [read_head,read_head] at h
  exact (by decide : (1 : ℚ) ≠ 0) (congrFun h 0)

end Rational
end GLCFoundations.FieldStages.Weights.Telescope.Idem
