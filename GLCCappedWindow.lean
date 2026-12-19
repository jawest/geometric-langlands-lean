import GLCCappedPreserve
import GLCWindowDetect

/-! A finite list of objects and arrows can be closed under one chosen
internal cone, provided that we can move its tip outside the list. -/
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union
open Windows (Bounds part increasing)
variable {J : Type u} [SmallCategory J] {n : ℕ} {w : Bounds J}

structure Closed (w : Bounds J) where
  tip : J
  mem : tip ∈ w.1
  leg : ∀ i ∈ w.1, i ⟶ tip
  law : ∀ i j (a : i ∈ w.1) (b : j ∈ w.1) (f : i ⟶ j),
    label f ∈ w.2 → f ≫ leg j b = leg i a
  incl : ∀ i (a : i ∈ w.1), label (leg i a) ∈ w.2
  unit : label (𝟙 tip) ∈ w.2

theorem transport {i j a b : J} (f : a ⟶ b) (h : i = a) (e : j = b) :
    label (eqToHom h ≫ f ≫ eqToHom e.symm) = label f := by
  subst i j
  simp

namespace Closed
variable (c : Closed w)

def word (x : (part w : SSet) _⦋n⦌) : Patch J n :=
  ⟨x.val.down,c.tip,fun i => c.leg _ (x.property.1 i),
    fun i j f => c.law _ _ _ _ _ (x.property.2 i j f)⟩

theorem inside (x : (part w : SSet) _⦋n⦌) :
    (ULift.up (c.word x).word : (shape J) _⦋n+1⦌) ∈ (part w).obj _ := by
  constructor
  · intro i
    change (c.word x).node i ∈ w.1
    by_cases h : i.val < n+1
    · rw [Patch.old _ h]; exact x.property.1 _
    rw [Patch.last _ h]; exact c.mem
  intro i j f
  change label ((c.word x).extend f) ∈ w.2
  rw [Patch.extend]
  split
  next h =>
    dsimp only
    rw [transport _ _ ((c.word x).old h)]
    exact x.property.2 _ _ _
  split
  next h =>
    rw [assoc,transport _ _ ((c.word x).last (i := j) (by assumption))]
    exact c.incl _ _
  next h =>
    simpa only [id_comp] using
      (show label (eqToHom ((c.word x).last h) ≫ 𝟙 (c.word x).tip ≫
        eqToHom ((c.word x).last (i := j) (by assumption)).symm) ∈ w.2 from
        by rw [transport _ _ ((c.word x).last (i := j) (by assumption))];exact c.unit)

def cap : EndCap (𝟙 (part w : SSet)) where
  top := ⟨vertex c.tip,fun _ => c.mem,fun _ _ _ => c.unit⟩
  add x := ⟨_,c.inside x⟩
  head x := Subtype.ext (ULift.ext _ _ (c.word x).first)
  tail x := Subtype.ext (ULift.ext _ _ (c.word x).tip_eq)
  pull f x := Subtype.ext (ULift.ext _ _ ((c.word x).pull_word f))

end Closed

def NoWeakTop (J : Type u) [SmallCategory J] := ∀ j : J, ∃ i : J, IsEmpty (i ⟶ j)

variable [IsFiltered J]

theorem fresh (h : NoWeakTop J) (O : Finset J) (F : Finset (Ar J)) :
    ∃ b ∉ O, ∃ g : ∀ i ∈ O, i ⟶ b, ∀ i j (a : i ∈ O) (b : j ∈ O) (f : i ⟶ j),
      label f ∈ F → f ≫ g j b = g i a := by
  obtain ⟨a,g,e⟩ := to_common O F
  obtain ⟨x,hx⟩ := h a
  obtain ⟨b,u,v,_⟩ := IsFilteredOrEmpty.cocone_objs a x
  exact ⟨b,fun hb => hx.false (v ≫ g b hb),fun i p => g i p ≫ u,fun i j p q f hf =>
    by rw [← assoc,e i j p q f hf]⟩

theorem close (h : NoWeakTop J) (w : Bounds J) :
    ∃ r ≥ w, Nonempty (Closed r) := by
  let O := w.1 ∪ w.2.image Sigma.fst ∪ w.2.image (fun a => a.2.1)
  obtain ⟨b,hb,g,e⟩ := fresh h O w.2
  let V := insert b O
  let l (i : J) (a : i ∈ V) : i ⟶ b :=
    if z : i = b then eqToHom z else g i ((Finset.mem_insert.mp a).resolve_left z)
  have lb : l b (Finset.mem_insert_self _ _) = 𝟙 b := by simp [l]
  have lo (i : J) (a : i ∈ O) : l i (Finset.mem_insert_of_mem a) = g i a :=
    dif_neg (fun p : i = b => hb (p ▸ a))
  let L : {i // i ∈ V} → Ar J := fun i => label (l i.val i.property)
  let E := (Set.finite_range L).toFinset
  have add (i : J) (a : i ∈ V) : label (l i a) ∈ w.2 ∪ E :=
    Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨⟨i,a⟩,rfl⟩)
  refine ⟨(V,w.2 ∪ E),⟨fun _ t => Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ t)),Finset.subset_union_left⟩,
    ⟨⟨b,Finset.mem_insert_self _ _,l,?_,add,by simpa only [lb] using add b (Finset.mem_insert_self _ _)⟩⟩⟩
  intro i j a d f hf
  rcases Finset.mem_union.mp hf with old|new
  · have ai : i ∈ O := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨label f,old,rfl⟩))
    have aj : j ∈ O := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨label f,old,rfl⟩)
    rw [lo i ai,lo j aj,e i j ai aj f old]
  obtain ⟨⟨x,p⟩,eq⟩ := (Set.Finite.mem_toFinset (Set.finite_range L)).mp new
  change (⟨x,b,l x p⟩ : Ar J) = ⟨i,j,f⟩ at eq
  cases eq
  rw [lb,comp_id]

end GLCFoundations.FilteredField.Capped
