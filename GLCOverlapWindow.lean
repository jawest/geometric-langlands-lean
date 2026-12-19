import GLCOverlapInitial
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right ( tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Windows (Bounds part)
open SpaceBridge (Out)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] [IsFiltered J]
  {g : shape J ⟶ ambient k} {B : Ch k} {w : ConeData g 0}
  {y : ConeData (g ≫ Spaces.toSpaces B) 0} {A : P.Subcomplex}

local notation "D" => g ≫ Spaces.toSpaces B

/-- On a proper chart one can always enlarge, supply the comparison,
and fill at its moved source with the prescribed boundary transport.
The remaining three-sided extension is on the intersection only. -/
theorem available {m : (A : SSet) ⟶ Out (mapped B w) y}
    {α : P ⟶ Right.space (mapped B w).tip y.tip}
    (u : Chart m α) (h : u.dom ≠ ⊤) :
    ∃ (i : Bounds J) (q : ConeData (Probe.piece g i) 0) (e : ConeData (Probe.piece g i) 1),
      ¬ part i ≤ u.dom ∧ IsColimitVertex (Probe.piece g i) q ∧
      (under _).δ 1 e = q ∧ (under _).δ 0 e = seen (part i) w ∧
      ∃ (N : P ⟶ Out ((onPart (Spaces.toSpaces B) g (part i)).app _ q) (seen (part i) y))
        (F : (A : SSet) ⊗ 𝕀 ⟶ Tail (X := under ((part i).ι ≫ D)) (seen (part i) y)),
        (∀ t x j, (start _).app t (F.app t (x,j)) =
          route (X := under ((part i).ι ≫ D)) ((onPart (Spaces.toSpaces B) g (part i)).app _ e) j) ∧
        (∀ t (x : A.obj t), (F.app t (x,clock t 0)).val = (N.app t x.val).val) ∧
        ∀ t x, (F.app t (x,clock t 1)).val = (view D (part i)).app _ (m.app t x).val := by
  have missing : ∃ i : Bounds J, ¬ part i ≤ u.dom := by
    by_contra! v
    apply h
    apply top_unique
    intro t x _
    obtain ⟨i,l⟩ := Windows.exhaust t x
    exact v i _ l
  obtain ⟨i,l⟩ := missing
  obtain ⟨q,hq⟩ := Probe.exists_piece g i
  obtain ⟨e,s,t⟩ := Square.initial_edge hq (seen (part i) w)
  have test := Probe.window_test (g := g) (w := w) (q := q) (a := e) B i hq s t
  exact ⟨i,q,e,l,hq,s,t,moved (d := D) (b := mapped B w) (y := y) (r := (part i).ι)
    (q := (onPart (Spaces.toSpaces B) g (part i)).app _ q)
    (e := (onPart (Spaces.toSpaces B) g (part i)).app _ e) test A m⟩

end GLCFoundations.FilteredField.Overlap
