import GLCProbeWindow
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Probe
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open MonoidalCategory SpaceBridge
open CoherentNerve.Span (reverse clock)
open Cylinder (point route route_start route_end route_id advance fiber inside)
local notation "𝕀" => EndpointPath.I
open Windows (Bounds part)
open Spaces (push applyCone)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {A : Ch k}
  {i j : J} {g : shape J ⟶ ambient k} {w : ConeData g 0}
variable {r s : Bounds J} {n : ℕ}

/-- Include every flag, with all composites. -/
def link (h : r ≤ s) : (part r : SSet) ⟶ (part s : SSet) where
  app _ x := ⟨x.val,Windows.increasing h _ x.property⟩
  naturality _ _ _ := rfl

/-- An external cone on a window already lives in some larger window.
No new tip outside the original list, nor countable enumeration, is needed. -/
theorem bounded_cap [IsFiltered J] (r : Bounds J) :
    ∃ (b : Bounds J) (u : r ≤ b), ∀ s, (hs : b ≤ s) → Nonempty (EndCap (link (u.trans hs))) := by
  obtain ⟨j,g,e⟩ := to_common r.1 r.2
  let L : {i // i ∈ r.1} → Ar J := fun i => label (g i.val i.property)
  let E := (Set.finite_range L).toFinset
  let b : Bounds J := (insert j r.1,insert (label (𝟙 j)) (r.2 ∪ E))
  have u : r ≤ b := ⟨fun _ h => Finset.mem_insert_of_mem h,
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)⟩
  refine ⟨b,u,?_⟩
  intro s hs
  have order := u.trans hs
  have tip : j ∈ s.1 := hs.1 (Finset.mem_insert_self _ _)
  have unit : label (𝟙 j) ∈ s.2 := hs.2 (Finset.mem_insert_self _ _)
  have incl (i : J) (a : i ∈ r.1) : label (g i a) ∈ s.2 :=
    hs.2 (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨⟨i,a⟩,rfl⟩)))
  let p {n : ℕ} (x : (part r : SSet) _⦋n⦌) : Patch J n :=
    ⟨x.val.down,j,fun i => g _ (x.property.1 i),
      fun i j f => e _ _ _ _ _ (x.property.2 i j f)⟩
  have mem {n : ℕ} (x : (part r : SSet) _⦋n⦌) :
      (ULift.up (p x).word : (shape J) _⦋n+1⦌) ∈ (part s).obj _ := by
    constructor
    · intro i
      change (p x).node i ∈ s.1
      by_cases h : i.val < n+1
      · rw [Patch.old _ h]; exact order.1 (x.property.1 _)
      rw [Patch.last _ h]; exact tip
    intro i j f
    change label ((p x).extend f) ∈ s.2
    rw [Patch.extend]
    split
    next h =>
      dsimp only
      rw [Capped.transport _ _ ((p x).old h)]
      exact order.2 (x.property.2 _ _ _)
    split
    next h =>
      rw [assoc,Capped.transport _ _ ((p x).last (i := j) (by assumption))]
      exact incl _ _
    next h =>
      simpa only [id_comp] using
        (show label (eqToHom ((p x).last h) ≫ 𝟙 (p x).tip ≫
          eqToHom ((p x).last (i := j) (by assumption)).symm) ∈ s.2 from
          by rw [Capped.transport _ _ ((p x).last (i := j) (by assumption))];exact unit)
  exact ⟨{
    top := ⟨vertex j,fun _ => tip,fun _ _ _ => unit⟩
    add := fun x => ⟨_,mem x⟩
    head := fun x => Subtype.ext (ULift.ext _ _ (p x).first)
    tail := fun x => Subtype.ext (ULift.ext _ _ (p x).tip_eq)
    pull := fun f x => Subtype.ext (ULift.ext _ _ ((p x).pull_word f)) }⟩

/-- Here even the input family and its target cone need only be defined
on the larger window. No global comparison or compatible choices are assumed. -/
def Through (A : Ch k) (g : shape J ⟶ ambient k) (r : Bounds J) : Prop :=
  ∃ (b : Bounds J) (u : r ≤ b), ∀ s, ∀ hs : b ≤ s,
    ∀ (q : ConeData (piece g r) 0), IsColimitVertex (piece g r) q →
    ∀ w : ConeData (piece g s) 0,
    (∃ a : ConeData (piece g r) 1, (under (piece g r)).δ 1 a = q ∧
      (under (piece g r)).δ 0 a = (restrict (link (u.trans hs)) rfl).app _ w) ∧
    ∀ a : ConeData (piece g r) 1, (under (piece g r)).δ 1 a = q →
      (under (piece g r)).δ 0 a = (restrict (link (u.trans hs)) rfl).app _ w →
      ImageTest (Spaces.toSpaces A) (link (u.trans hs)) w q a

theorem through [IsFiltered J] (A : Ch k) (g : shape J ⟶ ambient k) (r : Bounds J) :
    Through A g r := by
  letI := Spaces.quasicategory.{u}
  obtain ⟨b,u,e⟩ := bounded_cap r
  refine ⟨b,u,?_⟩
  intro s hs q hq w
  let l := link (u.trans hs)
  exact ⟨Square.initial_edge hq ((restrict l rfl).app _ w),
    fun a i j => probe (S := ambient k) (T := Spaces.nerve.{u})
      (d := piece g s) (r := l) (q := q) (b := w) (e := a)
      (Spaces.toSpaces A) (e s hs).some hq i j⟩

end GLCFoundations.FilteredField.Probe
