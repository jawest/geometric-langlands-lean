import GLCOrdTracks

/-! The telescope is a colimit over the ordinal nerve. On rational
lines the maps into the cone from distinct summands differ strictly,
so the new composite triangles carry nondegenerate paths. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}
open SimplicialCategory CoherentNerve.Corner
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
variable {a b : ℕ}

theorem sequential :
    IsColimitVertex (extended f) (chosen f) ∧
    (chosen f).tip = Right.point (telescope f) ∧
    (forgetComposites f).app _ (chosen f) = cocone f ∧
    ∀ (a b : ℕ) (h : a ≤ b), (ambient k).δ 2 (triangle f h) = edge (chain f h) ∧
      (ambient k).δ 1 (triangle f h) = edge (legMap f a) ∧
      (ambient k).δ 0 (triangle f h) = edge (legMap f b) ∧
      (sHom _ _).δ 1 (path f h) = homEquiv' _ _ (legMap f a) ∧
      (sHom _ _).δ 0 (path f h) = homEquiv' _ _ (chain f h ≫ legMap f b) :=
  ⟨universal f,tip_eq f,chosen_restrict f,fun _ _ h =>
    ⟨front_edge f h,left_leg f h,right_leg f h,path_start f h,path_end f h⟩⟩

theorem strict_of_degenerate (h : a ≤ b)
    (e : ∃ x, (sHom (F a) (telescope f)).σ 0 x = path f h) :
    legMap f a = chain f h ≫ legMap f b := by
  obtain ⟨x,hx⟩ := e
  apply (homEquiv' _ _).injective
  rw [← path_start f h,← path_end f h,← hx]
  let M := sHom (F a) (telescope f)
  exact (congrFun (M.δ_comp_σ_succ (i := (0 : Fin 1))) x).trans
    (congrFun (M.δ_comp_σ_self (i := (0 : Fin 1))) x).symm

namespace Rational
open Test (maps lines coeff entry)
open SignedSpan.Rational (line value)
open CochainComplex HomologicalComplex

theorem distinct (h : a < b) :
    legMap maps a ≠ chain maps h.le ≫ legMap maps b := by
  intro e
  have eq : inc lines a = chain maps h.le ≫ inc lines b := by
    apply HomologicalComplex.hom_ext
    intro i
    have r := congrArg (fun g : lines a ⟶ telescope maps =>
      g.f i ≫ (mappingCone.snd (diff maps)).v i i (add_zero _)) e
    dsimp only [legMap] at r
    simp only [comp_f,Category.assoc,mappingCone.inr_f_snd_v,Category.comp_id] at r
    exact r
  have test := congrArg (fun g : lines a ⟶ sum lines => g ≫ Test.proj a) eq
  dsimp only at test
  rw [entry,if_pos rfl,Category.assoc,entry,if_neg h.ne',comp_zero] at test
  have z : (1 : ℚ) = SignedSpan.Rational.value 0 :=
    SignedSpan.Rational.value_a.symm.trans (congrArg SignedSpan.Rational.value test)
  simp [SignedSpan.Rational.value] at z

theorem moving (h : a < b) :
    ¬ ∃ x, (sHom line (telescope maps)).σ 0 x = path maps h.le :=
  fun e => distinct h (strict_of_degenerate maps h.le e)

/-- The two-step arrow lies outside the spine. The path selected
by the extension really moves, and the old signed track is unchanged. -/
theorem regression (j : ℕ) :
    IsColimitVertex (extended maps) (chosen maps) ∧
    coeff j (path maps (Nat.le_add_right j 1)) = -1 ∧
    (¬ ∃ z, inclusion.app _ z = interval.{1} (Nat.le_add_right j 2)) ∧
    ¬ ∃ x, (sHom line (telescope maps)).σ 0 x = path maps (Nat.le_add_right j 2) := by
  refine ⟨universal maps,?_,?_,moving (a := j) (b := j+2) (by omega)⟩
  · rw [path_adjacent];exact Test.trace j
  intro e
  have u : j+2 ≤ j+1 := (range_iff _).mp e 1
  omega
end Rational

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
