import GLCMatchingSimultaneous
import GLCCappedWindow
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Matching
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (arr extend)
open FiniteSubcomplex.Envelope
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Windows (Bounds part)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {ι : Type u} {J : Type u} [SmallCategory J] {w : Bounds J}
open Capped (Closed NoWeakTop)

/-- Retain all ambient window arrows among the chosen objects and the
common vertex. In particular this keeps composite labels and cap legs. -/
def piece (c : Closed w) (O : Finset J) : (shape J).Subcomplex :=
  part (insert c.tip O,w.2)

theorem stable (c : Closed w) (O : Finset J) (h : O ⊆ w.1) :
    Stable c.cap (piece c O) where
  sub := Windows.increasing (show (insert c.tip O,w.2) ≤ w from
    ⟨Finset.insert_subset c.mem h,le_rfl⟩)
  tip := ⟨fun _ => Finset.mem_insert_self _ _,fun _ _ _ => c.unit⟩
  add := by
    intro n x e
    refine ⟨?_,(c.inside x).2⟩
    intro i
    change (c.word x).node i ∈ insert c.tip O
    by_cases h : i.val < n+1
    · rw [Patch.old _ h]; exact e.1 _
    rw [Patch.last _ h]; exact Finset.mem_insert_self _ _

theorem contains (c : Closed w) {v : Bounds J} (h : v ≤ w) :
    part v ≤ piece c v.1 :=
  Windows.increasing (show v ≤ (insert c.tip v.1,w.2) from
    ⟨Finset.subset_insert _ _,h.2⟩)

/-- A single internal cone for a finite list. The resulting enlarged
pieces include the old windows. Their union need not be the full window. -/
theorem batch [IsFiltered J] [Finite ι] (fresh : NoWeakTop J)
    (v : ι → Bounds J) (start : Bounds J) :
    ∃ (w : Bounds J) (c : Closed w), start ≤ w ∧
      ∀ i, v i ≤ w ∧ part (v i) ≤ piece c (v i).1 ∧ Stable c.cap (piece c (v i).1) := by
  letI := Fintype.ofFinite ι
  obtain ⟨w,h,⟨c⟩⟩ := Capped.close fresh (start ⊔ Finset.univ.sup v)
  refine ⟨w,c,le_sup_left.trans h,fun i => ?_⟩
  have l : v i ≤ w := (Finset.le_sup (f := v) (Finset.mem_univ i)).trans (le_sup_right.trans h)
  exact ⟨l,contains c l,stable c _ l.1⟩

/-- A single endpoint piece suffices to decide existence. -/
theorem one [SSet.Quasicategory S] {d : shape J ⟶ S} {b y : ConeData d 0}
    {A : P.Subcomplex} (a : (A : SSet) ⟶ Out b y) (c : Closed w) :
    (∃ H : P ⟶ Out (seen (part w) b) (seen (part w) y), A.ι ≫ H = a ≫ cut (part w) b y) ↔
    (∃ H : P ⟶ Out (seen (piece c ∅) b) (seen (piece c ∅) y), A.ι ≫ H = a ≫ cut (piece c ∅) b y) := by
  have h := stable c ∅ (Finset.empty_subset _)
  constructor
  · rintro ⟨H,e⟩
    refine ⟨H ≫ shrink b y h.sub,?_⟩
    rw [← assoc,e];rfl
  rintro ⟨H,e⟩
  let r : Data a (fun _ : PUnit.{u+1} => piece c ∅) :=
    ⟨fun _ => H,fun _ => e,fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨F,p,_⟩ := simultaneous (fun _ => h) r
  exact ⟨F,p⟩

end GLCFoundations.FilteredField.Matching
