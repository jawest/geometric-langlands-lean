import GLCCommaFinalPrism
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.CommaFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly FilteredField
open CoherentNerve.Span (reverse clock turn)
open EndpointPath (I hold)
open PathExtension (endpoint)
open DirectFinal (Good contracted)
open Windows (Bounds part)
variable {J C D : Type u} [SmallCategory J] [SmallCategory C] [SmallCategory D]
  {S E : SSet.{u+1}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

variable [IsFiltered J] (h : Capped.NoWeakTop J) (j : J)

include j h in
theorem bigger (s : Finset (Bounds J)) (g : ∀ r ⊂ s, Bounds J) :
    ∃ b : Bounds J, j ∈ b.1 ∧ Nonempty (Capped.Closed b) ∧
      (∀ q ∈ s, q ≤ b) ∧ ∀ r (a : r ⊂ s), g r a ≤ b := by
  haveI : Finite {r : Finset (Bounds J) // r ⊂ s} := by
    apply Finite.of_injective (fun r : {r : Finset (Bounds J) // r ⊂ s} =>
      (⟨r.val,Finset.mem_powerset.mpr r.property.1⟩ : ↥s.powerset))
    exact fun _ _ l => Subtype.ext (congrArg (fun x : ↥s.powerset => x.val) l)
  let v := fun r : {r : Finset (Bounds J) // r ⊂ s} => g r.val r.property
  let a := insert (({j},∅) : Bounds J) (s ∪ (Set.finite_range v).toFinset)
  obtain ⟨b,m,k⟩ := Capped.close h (a.sup id)
  have u (w : Bounds J) (e : w ∈ a) : w ≤ b := (Finset.le_sup (f:=id) e).trans m
  exact ⟨b,(u ({j},∅) (Finset.mem_insert_self _ _)).1 (Finset.mem_singleton_self _),k,
    fun q l => u q (Finset.mem_insert_of_mem (Finset.mem_union_left _ l)),
    fun r l => u _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).mpr ⟨⟨r,l⟩,rfl⟩)))⟩

def grow (h : Capped.NoWeakTop J) (j : J) :=
  Finset.strongInduction (p:=fun _ : Finset (Bounds J) => Bounds J)
    fun s g => (bigger h j s g).choose

include j h in
/-- A nonempty cosieve has the relative section property. Each larger finite
window includes all previously chosen legs for every proper sub-batch. -/
theorem full (P : J → Prop) (up : ∀ i, (j ⟶ i) → P i) : Good (above P) ⊤ := by
  let b := grow h j
  have spec (s : Finset (Bounds J)) : j ∈ (b s).1 ∧ Nonempty (Capped.Closed (b s)) ∧
      (∀ q ∈ s, q ≤ b s) ∧ ∀ r ⊂ s, b r ≤ b s := by
    have e : b s = (bigger h j s (fun r _ => b r)).choose :=
      Finset.strongInduction_eq (p:=fun _ : Finset (Bounds J) => Bounds J)
        (fun s g => (bigger h j s g).choose) s
    rw [e]
    exact (bigger h j s (fun r _ => b r)).choose_spec
  let L := fun s => region (b s)
  have mon : Monotone L := by
    intro s r l
    by_cases e : s = r
    · rw [e]
    intro t
    exact Windows.increasing ((spec r).2.2.2 _ (lt_of_le_of_ne l e)) t
  have top : (⨆ s, L s) = ⊤ := by
    apply top_unique
    intro t z _
    obtain ⟨q,e⟩ := Windows.exhaust (J:=J) t z
    exact (le_iSup L {q}) t (Windows.increasing ((spec {q}).2.2.1 q
      (Finset.mem_singleton_self _)) t e)
  rw [← top]
  intro E p hp T A w
  apply ApexFill.finiteUnion (Good (above P)) (DirectFinal.chain _) L mon _ hp w
  intro s
  obtain ⟨e,⟨c⟩,_⟩ := spec s
  exact raised c P (up _ (c.leg _ e))

end GLCFoundations.CommaFinal
