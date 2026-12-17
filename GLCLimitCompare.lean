import GLCLimitSimplices
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}
variable {A B U V W : Ch k} (n : ℕ)
open Opposite
open CategoryTheory.Abelian.DoldKan (N)

theorem after_natural (a : PerfectNerve.Good A) (b : PerfectNerve.Good B) (g : A ⟶ B) :
    effect n (colimMap (onSource f g)) ≫ (afterColimit f n a).hom =
      (afterColimit f n b).hom ≫ pull n g (telescope f) := by
  apply (sourceColimit f n B).hom_ext
  intro i
  change effect n (colimit.ι (spaces f B) i) ≫ _ =
    effect n (colimit.ι (spaces f B) i) ≫ _
  let b₁ := effect n (colimit.ι (spaces f B) i)
  let a₁ := effect n (colimit.ι (spaces f A) i)
  let r := effect n (colimMap (onSource f g))
  let p := (afterColimit f n a).hom
  let q := (afterColimit f n b).hom
  let v := pull n g (F i)
  let w := pull n g (telescope f)
  calc
    b₁ ≫ r ≫ p = (b₁ ≫ r) ≫ p := (assoc _ _ _).symm
    _ = (v ≫ a₁) ≫ p := congrArg (fun h => h ≫ p) (before_leg f n g i)
    _ = v ≫ push n A (legMap f i) := (assoc v a₁ p).trans
      (congrArg (fun h => v ≫ h) (after_leg f n a i))
    _ = push n B (legMap f i) ≫ w := (interchange n g (legMap f i)).symm
    _ = b₁ ≫ q ≫ w := (congrArg (fun h => h ≫ w) (after_leg f n b i).symm).trans
      (assoc b₁ q w)

open Coherent (stepMap)
variable (D : naturals ⟶ ambient k)

/-- The simplicial-module diagram uses the actual consecutive maps. -/
theorem consecutive (A : Ch k) (i : ℕ) :
    (spaces (stepMap D) A).map (homOfLE (Nat.le_succ i)) =
      (simplicialMapping k).map ((𝟙 A).op,stepMap D i) := by
  unfold spaces
  rw [Functor.comp_map,Functor.ofSequence_map_homOfLE_succ]
  rfl

theorem compare (a : PerfectNerve.Good A) :
    Cocones.IsColimitVertex D (Coherent.chosen D) ∧
    ∃ e : hom n (direct (stepMap D) A) ≅ mappingHomology k n A (Coherent.apex D),
      (∀ i, effect n (colimit.ι (spaces (stepMap D) A) i) ≫ e.hom =
        push n A (Coherent.leg D i)) ∧
      ∀ i j (h : i ≤ j), effect n ((spaces (stepMap D) A).map (homOfLE h)) =
        push n A (Coherent.arrowAt D h) :=
  ⟨Coherent.universal D,afterColimit (stepMap D) n a,after_leg _ _ a,
    fun _ _ h => stage_map n D A h⟩

end GLCFoundations.FieldStages.Weights.Telescope.Compact
