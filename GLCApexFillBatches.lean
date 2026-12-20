import GLCApexFillChain
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.ApexFill
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open SpaceBridge (Out)
open Overlap (Chart seen cut)
open Matching (shrink)
open Neighborhood (Window)
open EndpointPath (I hold)
open PathExtension (endpoint)
open CoherentNerve.Span (clock)
open ChosenFiniteProducts (toUnit)
variable {K S P X Y : SSet.{u+1}} {d : K ⟶ S} {b y : ConeData d 0}
  {A : P.Subcomplex} {U V W : K.Subcomplex}

variable {J : Type*} {L : Type*} [CompleteLattice L]

/-- Each finite subset of the union of a nonempty chain already
occurs in one member. The elements can be entire simplices. -/
theorem contain (D : Set (Set J)) (c : D.Nonempty) (l : IsChain (· ≤ ·) D)
    (s : Finset J) (e : ↑s ⊆ ⋃₀ D) : ∃ U ∈ D, ↑s ⊆ U := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,c.choose_spec,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,p,q⟩ := ih (fun _ a => e (Finset.mem_insert_of_mem a))
    obtain ⟨V,w,j⟩ := Set.mem_sUnion.mp (e (Finset.mem_insert_self i s))
    obtain ⟨W,t,u,v⟩ := l.directedOn _ p _ w
    exact ⟨W,t,by rw [Finset.coe_insert];exact Set.insert_subset (v j) (q.trans u)⟩

def batch (f : Finset J → L) (T : Set J) (r : Finset J) :=
  ⨆ s : Finset J, ⨆ (_ : ↑s ⊆ T), f (s ∪ r)

theorem batch_mono (f : Finset J → L) (r : Finset J) :
    Monotone (fun T => batch f T r) := by
  intro S T e
  exact iSup₂_le (fun s h => le_iSup₂_of_le s (Set.Subset.trans h e) le_rfl)

theorem insertBatch (f : Finset J → L) (hf : Monotone f) (T : Set J) (j : J) (r : Finset J) :
    batch f (insert j T) r = batch f T (insert j r) := by
  apply le_antisymm
  · refine iSup₂_le fun s h => le_iSup₂_of_le (s.erase j) ?_ (hf ?_)
    · intro x hx
      obtain ⟨ne,v⟩ := Finset.mem_erase.mp hx
      exact (Set.mem_insert_iff.mp (h v)).resolve_left ne
    intro x hx
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert] at hx ⊢
    tauto
  refine iSup₂_le fun s h => le_iSup₂_of_le (insert j s) ?_ (hf ?_)
  · rw [Finset.coe_insert]
    exact Set.insert_subset_insert h
  intro x hx
  simp only [Finset.mem_union,Finset.mem_insert] at hx ⊢
  tauto

/-- Convert closure under nonempty chains to closure under increasing
finite batches. The stronger induction invariant allows every fixed
finite batch to be inserted, even after a limit step. -/
theorem finiteUnion (F : L → Prop)
    (chainClosed : ∀ D : Set L, D.Nonempty → IsChain (· ≤ ·) D → (∀ x ∈ D, F x) → F (sSup D))
    (f : Finset J → L) (hf : Monotone f) (localF : ∀ s, F (f s)) : F (⨆ s, f s) := by
  let E : Set (Set J) := {T | ∀ r, F (batch f T r)}
  have initial : (∅ : Set J) ∈ E := by
    intro r
    have e : batch f ∅ r = f r := by
      apply le_antisymm
      · refine iSup₂_le fun s h => hf ?_
        have t : s = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun _ e => h e)
        simp [t]
      exact le_iSup₂_of_le ∅ (by simp) (by simp)
    rw [e];exact localF _
  have closed : ∀ D ⊆ E, IsChain (· ≤ ·) D → ∀ x ∈ D, ∃ v ∈ E, ∀ w ∈ D, w ≤ v := by
    intro D h l x p
    refine ⟨⋃₀ D,?_,fun _ g => Set.subset_sUnion_of_mem g⟩
    intro r
    let u := fun T => batch f T r
    have eq : batch f (⋃₀ D) r = sSup (u '' D) := by
      apply le_antisymm
      · refine iSup₂_le fun s e => ?_
        obtain ⟨T,t,a⟩ := contain D ⟨x,p⟩ l s e
        exact (show f (s ∪ r) ≤ u T from le_iSup₂_of_le s a le_rfl).trans
          (le_sSup (Set.mem_image_of_mem _ t))
      exact sSup_le (by rintro _ ⟨T,t,rfl⟩;exact batch_mono f r (Set.subset_sUnion_of_mem t))
    rw [eq]
    refine chainClosed _ ⟨_,Set.mem_image_of_mem _ p⟩ ?_ ?_
    · rintro _ ⟨Y,i,rfl⟩ _ ⟨Z,j,rfl⟩ ne
      exact (l i j (fun e => ne (congrArg u e))).imp (fun p => batch_mono f r p) (fun p => batch_mono f r p)
    rintro _ ⟨T,t,rfl⟩; exact h t r
  obtain ⟨T,_,m⟩ := zorn_le_nonempty₀ E closed ∅ initial
  have all (x : J) : x ∈ T :=
    (m.2 (show insert x T ∈ E by intro r; rw [insertBatch f hf]; exact m.1 _) (Set.subset_insert _ _))
      (Set.mem_insert _ _)
  have eq : batch f T ∅ = ⨆ s, f s := by
    apply le_antisymm (iSup₂_le fun s _ => le_iSup f (s ∪ ∅))
    exact iSup_le fun s => le_iSup₂_of_le s (fun x _ => all x) (by simp)
  exact eq ▸ m.1 ∅

end GLCFoundations.ApexFill
