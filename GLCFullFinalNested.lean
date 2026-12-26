import GLCFullFinal

/-! Two-stage extension along nested full final rows. -/
open CategoryTheory Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FullFinal.Nested
open CoherentNerve Cocones Assembly PathExtension EndpointPath FiniteSubcomplex DirectFinal
open Envelope (index)
open Poset (shape)

variable {B L K J S T : SSet.{u+1}} {i : L ⟶ K} {j : K ⟶ J} {d : J ⟶ S}

abbrev cut (i : L ⟶ K) (d : K ⟶ S) : under d ⟶ under (i ≫ d) :=
  restrict i rfl

/-- No choice of a lift is involved in restriction. -/
theorem stages : cut j d ≫ cut i (j ≫ d) = cut (i ≫ j) d := rfl

theorem forward (p : S ⟶ T) :
    Spaces.push p d ≫ cut j (d ≫ p) = cut j d ≫ Spaces.push p (j ≫ d) := rfl

/-- Lift any parameterized row family twice. -/
theorem extend [SSet.Quasicategory S] (hi : FinalSections i) (hj : FinalSections j)
    (a : B ⟶ under (i ≫ j ≫ d)) :
    ∃ (y : B ⟶ under (j ≫ d)) (z : B ⟶ under d),
      y ≫ cut i (j ≫ d) = a ∧ z ≫ cut j d = y := by
  obtain ⟨s,hs⟩ := (coversOfSections (c := j ≫ d) hi rfl).section_exists
  obtain ⟨t,ht⟩ := (coversOfSections (c := d) hj rfl).section_exists
  exact ⟨a ≫ s,(a ≫ s) ≫ t,by rw [Category.assoc,cut,hs,Category.comp_id],
    by rw [Category.assoc,cut,ht,Category.comp_id]⟩

/-- Compare an independent direct lift with any two-stage lift. The
first cylinder is on the middle row. The second lifts it with both
endpoints prescribed. In particular the full inner family stays fixed. -/
theorem align [SSet.Quasicategory S] (hi : FinalSections i) (hj : FinalSections j)
    {a : B ⟶ under (i ≫ j ≫ d)} {m z : B ⟶ under d} {y : B ⟶ under (j ≫ d)}
    (hm : m ≫ cut (i ≫ j) d = a) (hy : y ≫ cut i (j ≫ d) = a)
    (hz : z ≫ cut j d = y) :
    ∃ H : B ⊗ I ⟶ under d, endpoint _ 0 ≫ H = m ∧ endpoint _ 1 ≫ H = z ∧
      H ≫ cut (i ≫ j) d = hold _ ≫ a ∧ H ≫ target d = hold _ ≫ m ≫ target d := by
  let f : Fin 2 → (B ⟶ under (j ≫ d)) := Fin.cases (m ≫ cut j d) (fun _ => y)
  have h : Covers (cut i (j ≫ d)) := coversOfSections hi rfl
  obtain ⟨G,u,w⟩ := h.cylinder (hold _ ≫ a) f (by
    intro l
    fin_cases l
    · exact hm
    exact hy)
  let g : Fin 2 → (B ⟶ under d) := Fin.cases m (fun _ => z)
  have t : Covers (cut j d) := coversOfSections hj rfl
  obtain ⟨H,r,e⟩ := t.cylinder G g (by
    intro l
    rw [w]
    fin_cases l
    · rfl
    exact hz)
  have v : H ≫ cut (i ≫ j) d = hold _ ≫ a := by
    rw [← stages,← Category.assoc,r,u]
  refine ⟨H,e 0,e 1,v,?_⟩
  change (H ≫ cut (i ≫ j) d) ≫ target _ = _
  rw [v,← hm]
  rfl

/-- The same comparison detects the colimit property pointwise,
including after postcomposition into any quasicategory of this size.
Only the target of the probe must be a quasicategory here. -/
theorem detect [SSet.Quasicategory T] (hi : FinalSections i) (hj : FinalSections j)
    {m z : B ⟶ under d} (e : m ≫ cut (i ≫ j) d = z ≫ cut (i ≫ j) d)
    (p : S ⟶ T) (x : B _⦋0⦌) :
    IsColimitVertex (d ≫ p) (Spaces.applyCone p (m.app _ x)) ↔
    IsColimitVertex (d ≫ p) (Spaces.applyCone p (z.app _ x)) := by
  have h (w : B ⟶ under d) :
      IsColimitVertex (d ≫ p) (Spaces.applyCone p (w.app _ x)) ↔
      IsColimitVertex (i ≫ j ≫ d ≫ p)
        (Spaces.applyCone p ((w ≫ cut (i ≫ j) d).app _ x)) :=
    (detectSections hj rfl _).trans (detectSections hi rfl _)
  exact (h m).trans (by rw [e]; exact (h z).symm)

/-- On ordinary full final order maps, redo both lifts after applying
a probe, starting only from the prescribed inner row. Their comparison
with the given direct lift is relative to that row and the apex. -/
theorem afterProbe {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    [IsFiltered P] [IsFiltered Q] (f : P →o Q) (g : Q →o R)
    [f.monotone.functor.Full] [f.monotone.functor.Final]
    [g.monotone.functor.Full] [g.monotone.functor.Final]
    {e : shape R ⟶ S} [SSet.Quasicategory T] (p : S ⟶ T)
    (m : B ⟶ under e) (a : B ⟶ under (index f ≫ index g ≫ e))
    (hm : m ≫ cut (index f ≫ index g) e = a) :
    ∃ (y : B ⟶ under (index g ≫ e ≫ p)) (z : B ⟶ under (e ≫ p)),
      y ≫ cut (index f) _ = a ≫ Spaces.push p _ ∧ z ≫ cut (index g) _ = y ∧
      (∀ x : B _⦋0⦌, IsColimitVertex (e ≫ p) (Spaces.applyCone p (m.app _ x)) ↔
        IsColimitVertex (e ≫ p) (z.app _ x)) ∧
      ∃ H : B ⊗ I ⟶ under (e ≫ p),
        endpoint _ 0 ≫ H = m ≫ Spaces.push p e ∧ endpoint _ 1 ≫ H = z ∧
        H ≫ cut (index f ≫ index g) _ = hold _ ≫ a ≫ Spaces.push p _ ∧
        H ≫ target _ = hold _ ≫ m ≫ target e ≫ p := by
  have hi : FinalSections (index f) := ofFinal f
  have hj : FinalSections (index g) := ofFinal g
  obtain ⟨y,z,hy,hz⟩ := extend (d := e ≫ p) hi hj (a ≫ Spaces.push p _)
  have u : (m ≫ Spaces.push p e) ≫ cut (index f ≫ index g) (e ≫ p) =
      a ≫ Spaces.push p _ := by
    exact congrArg (fun t => t ≫ Spaces.push p (index f ≫ index g ≫ e)) hm
  refine ⟨y,z,hy,hz,?_,align hi hj u hy hz⟩
  have v : z ≫ cut (index f ≫ index g) (e ≫ p) = a ≫ Spaces.push p _ := by
    exact (congrArg (fun t => t ≫ cut (index f) (index g ≫ e ≫ p)) hz).trans hy
  intro x
  exact detect hi hj (u.trans v.symm) (𝟙 T) x

end GLCFoundations.FullFinal.Nested
