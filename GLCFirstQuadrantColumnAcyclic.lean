import GLCFirstQuadrantVerticalElimination

open CategoryTheory
open GLCAmitsurAugmentation GLCFirstQuadrantCoordinates GLCFirstQuadrantElimination
open GLCFirstQuadrantVerticalElimination

noncomputable section
universe u
namespace GLCFirstQuadrantColumnAcyclic
variable {R : Type u} [CommRing R]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

variable (K : HomologicalComplex₂ (ModuleCat.{u} R) up up)
local notation "T" => K.total up

theorem closed_bottom_eq_zero (p : ℕ) (hp : (K.X p).ExactAt 0) (x : (K.X p).X 0)
    (hx : (K.X p).d 0 1 x = 0) : x = 0 := by
  rw [HomologicalComplex.exactAt_iff' _ 0 0 1 prev_zero (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hp
  obtain ⟨y,hy⟩ := (hp x).mp hx
  change (K.X p).d 0 0 y = x at hy
  rw [(K.X p).shape 0 0 (by decide)] at hy
  exact hy.symm

/-- Actual signed first-quadrant finite-diagonal totals are acyclic when
every vertical column is acyclic, including in degree zero. -/
theorem total_exact_of_columns (h : ∀ p q, (K.X p).ExactAt q) (n : ℕ) :
    (T).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ ((up).prev n) n (n+1) rfl (next_eq n),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((T).d ((up).prev n) n) ((T).d n (n+1))
  intro z
  refine ⟨?_,?_⟩
  · intro hz
    cases n with
    | zero =>
      have hred : BelowZero K 0 0 z := fun _ _ _ contra => (Nat.not_lt_zero _ contra).elim
      have hd := show BelowZero K 1 1 ((T).d 0 1 z) by rw [hz]; exact below_zero _ _ _
      have hz0 := closed_bottom_eq_zero K 0 (h 0 0) _ (leading_closed K 0 0 0 rfl z hred hd)
      have eq := bottom_representation K 0 z hred
      rw [hz0, map_zero] at eq
      exact ⟨0, by rw [←eq, map_zero]⟩
    | succ n =>
      rw [prev_succ]
      obtain ⟨b,hb⟩ := erase_through K (fun p q => h p (q+1)) n (n+1) le_rfl z
        (by rw [hz]; exact below_zero _ _ _)
      let y := z-(T).d n (n+1) b
      have hdy : (T).d (n+1) (n+2) y = 0 := by
        dsimp [y]
        rw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d, hz]; simp
      have hzero := closed_bottom_eq_zero K (n+1) (h (n+1) 0) _
        (leading_closed K (n+1) 0 (n+1) rfl y hb (by rw [hdy]; exact below_zero _ _ _))
      have eq := bottom_representation K (n+1) y hb
      rw [hzero,map_zero] at eq
      exact ⟨b, (sub_eq_zero.mp eq.symm).symm⟩
  · rintro ⟨b,rfl⟩
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]; simp

end GLCFirstQuadrantColumnAcyclic
