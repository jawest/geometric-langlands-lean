import GLCLimitArrows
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
open Simplicial SimplicialCategory Opposite
open Coherent (stepMap arrowAt apex leg)
open Ordinal (interval)
variable (D : naturals ⟶ ambient k) {i j l : ℕ}

/-- Every interval acts by the map induced by its actual coherent edge. -/
theorem stage_map (A : Ch k) (h : i ≤ j) :
    (stages (stepMap D) n A).map (homOfLE h) = push n A (arrowAt D h) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (encode n A (Coherent.obj D j)).injective
  change encode n A _ ((push n A (link (stepMap D) h)).hom x) = _
  exact (encode_push n (link (stepMap D) h) (A := A) x).trans (by
    rw [← actual];exact (encode_push n (arrowAt D h) (A := A) x).symm)

theorem equality (a : PerfectNerve.Good A)
    (x : mappingHomology k n A (Coherent.obj D i))
    (y : mappingHomology k n A (Coherent.obj D j)) :
    (push n A (Coherent.leg D i)).hom x = (push n A (Coherent.leg D j)).hom y ↔
    ∃ N, ∃ (p : i ≤ N) (q : j ≤ N),
      (push n A (arrowAt D p)).hom x = (push n A (arrowAt D q)).hom y := by
  simp only [← stage_map]
  exact detect (stepMap D) n a x y

/-- The comparison on normalized mapping homology, in every degree.
The legs used to define the isomorphism are the actual edges of the
chosen universal cocone. -/
def sequentialIso (a : PerfectNerve.Good A) :
    Limits.colimit (stages (stepMap D) n A) ≅ mappingHomology k n A (apex D) :=
  comparison (stepMap D) n a

theorem sequential (a : PerfectNerve.Good A) :
    Cocones.IsColimitVertex D (Coherent.chosen D) ∧
    (Coherent.chosen D).tip = Right.point (apex D) ∧
    Nonempty (IsColimit (cone (stepMap D) n A)) ∧
    (∀ i, Coherent.actualLeg D i = edge (Coherent.leg D i) ∧
      colimit.ι (stages (stepMap D) n A) i ≫ (sequentialIso n D a).hom = push n A (Coherent.leg D i)) ∧
    ∀ i j (h : i ≤ j), (stages (stepMap D) n A).map (homOfLE h) = push n A (arrowAt D h) :=
  ⟨Coherent.universal D,Coherent.tip_eq D,⟨isColimit _ _ a⟩,
    fun i => ⟨Coherent.leg_eq D i,on_leg _ _ a i⟩,fun _ _ h => stage_map n D A h⟩

theorem sequential_natural (a : PerfectNerve.Good A) (b : PerfectNerve.Good B) (g : A ⟶ B) :
    colimMap (whiskerLeft (Functor.ofSequence (stepMap D)) (sourceMap n g)) ≫
      (sequentialIso n D a).hom = (sequentialIso n D b).hom ≫ pull n g (apex D) :=
  natural (stepMap D) n a b g

end GLCFoundations.FieldStages.Weights.Telescope.Compact
