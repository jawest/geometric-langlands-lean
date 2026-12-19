import GLCMatchingWindows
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
open FieldStages.Weights (Ch ambient)
open Overlap (mapped onPart)
variable {k : Type u} [Field k] {B : Ch k} {g : shape J ⟶ ambient k} {b : ConeData g 0}

/-- All right-space parameter problems on the original source, together
with a match for the specified comparison from the window colimit. -/
def Realizes (B : Ch k) (b : ConeData g 0)
    {U : ι → (shape J).Subcomplex} {c : Closed w} (h : ∀ i, Stable c.cap (U i))
    (q : ConeData (Probe.piece g w) 0) (e : ConeData (Probe.piece g w) 1) : Prop :=
  ∀ {P : SSet.{u+1}} {A : P.Subcomplex} {y : ConeData (g ≫ Spaces.toSpaces B) 0}
    {a : (A : SSet) ⟶ Out (mapped B b) y} (r : Data a U),
    (∃ H : P ⟶ Out (seen (part w) (mapped B b)) (seen (part w) y),
      A.ι ≫ H = a ≫ cut (part w) (mapped B b) y ∧
      ∀ i, H ≫ shrink (mapped B b) y (h i).sub = r.val i) ∧
    ∀ j, ∃ u : Chart a (r.apexAt j), (∀ i, r.chart (fun k => (h k).tip) j i ≤ u) ∧
      u.dom ≤ part w ∧ Overlap.Fits u (part w) ((onPart (Spaces.toSpaces B) g (part w)).app _ q)
        ((onPart (Spaces.toSpaces B) g (part w)).app _ e)

theorem realizes [Nonempty ι] (B : Ch k) {c : Closed w}
    {U : ι → (shape J).Subcomplex} (h : ∀ i, Stable c.cap (U i))
    {q : ConeData (Probe.piece g w) 0} {e : ConeData (Probe.piece g w) 1}
    (s : (under _).δ 1 e = q) (t : (under _).δ 0 e = seen (part w) b) :
    Realizes B b h q e := by
  letI := Spaces.quasicategory.{u}
  intro P A y a r
  let p := onPart (Spaces.toSpaces B) g (part w)
  refine ⟨simultaneous h r,fun j => matched h r j (q := p.app _ q) (e := p.app _ e) ?_ ?_⟩
  · exact (congrFun (p.naturality (SimplexCategory.δ 1).op) e).symm.trans (congrArg (p.app _) s)
  exact (congrFun (p.naturality (SimplexCategory.δ 0).op) e).symm.trans
    ((congrArg (p.app _) t).trans (Overlap.part_end _ _ _ _))

/-- Choose the cap and comparison before the target or parameters.
Prescriptions are required on the enlarged pieces, including their cap legs. -/
theorem finite_windows [IsFiltered J] [Finite ι] [Nonempty ι] (fresh : NoWeakTop J)
    (v : ι → Bounds J) (start : Bounds J) (b : ConeData g 0) :
    ∃ (w : Bounds J) (c : Closed w), start ≤ w ∧ (∀ i, part (v i) ≤ piece c (v i).1) ∧
      ∃ (h : ∀ i, Stable c.cap (piece c (v i).1)) (q : ConeData (Probe.piece g w) 0)
        (e : ConeData (Probe.piece g w) 1), IsColimitVertex (Probe.piece g w) q ∧
        (under _).δ 1 e = q ∧ (under _).δ 0 e = seen (part w) b ∧ ∀ B : Ch k, Realizes B b h q e := by
  obtain ⟨w,c,l,h⟩ := batch fresh v start
  obtain ⟨q,hq⟩ := Probe.exists_piece g w
  obtain ⟨e,s,t⟩ := Square.initial_edge hq (seen (part w) b)
  exact ⟨w,c,l,fun i => (h i).2.1,fun i => (h i).2.2,q,e,hq,s,t,fun B => realizes B (c := c) (U := fun i => piece c (v i).1) (fun i => (h i).2.2) s t⟩

end GLCFoundations.FilteredField.Matching
