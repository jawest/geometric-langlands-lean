import GLCCappedWindow
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union
open Windows (Bounds part increasing)
open scoped Classical
open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {J : Type u} [SmallCategory J] [IsFiltered J] [Countable (Ar J)]

/-- Exhaust by windows closed under their own chosen cones. Include
all composites of each flag, even those not chosen as generators. -/
theorem exhaust (h : NoWeakTop J) : ∃ R : Tower (shape J), Internal R := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Ar J)
  let w : Ar J ↪ ℕ := ⟨f,hf⟩
  let v : J ↪ ℕ := ⟨fun i => w (label (𝟙 i)),
    fun _ _ e => congrArg Sigma.fst (w.injective e)⟩
  let a (n : ℕ) : Bounds J := (box v n,box w n)
  choose b hb c using close h
  let r : ℕ → Bounds J := Nat.rec (b (a 0)) (fun n x => b (x ⊔ a (n+1)))
  have step (i) : r i ≤ r (i+1) := le_sup_left.trans (hb _)
  have has (i) : a i ≤ r i := by
    cases i with
    | zero => exact hb _
    | succ i => exact le_sup_right.trans (hb _)
  let R : Tower (shape J) := {
    dom i := part (r i)
    mono := increasing.comp (monotone_nat_of_le_succ step)
    exhaust := by
      intro t x
      obtain ⟨i,l⟩ := (windows v w).exhaust t x
      exact ⟨i,increasing (has i) t l⟩ }
  refine ⟨R,fun i => ?_⟩
  cases i with
  | zero => exact ⟨(c (a 0)).some.cap⟩
  | succ i => exact ⟨(c (r i ⊔ a (i+1))).some.cap⟩

theorem unbounded {k : Type u} [Field k] {A : Ch k} (h : NoWeakTop J)
    (g : shape J ⟶ ambient k) (good : PerfectNerve.Good A) :
    ∃ x : ConeData g 0, IsColimitVertex g x ∧
      IsColimitVertex (g ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  obtain ⟨R,r⟩ := exhaust h
  apply preserved R g good r
  intro i j
  exact small_of_injective (f := fun x : (R.dom i : SSet).nonDegenerate j => x.val.val.down)
    (fun _ _ e => Subtype.ext (Subtype.ext (ULift.ext _ _ e)))

end GLCFoundations.FilteredField.Capped
