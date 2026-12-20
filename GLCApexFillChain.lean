import GLCApexFillState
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

/-- Glue full extension operations at a limit. No upper bound among
the chosen neighborhoods is required. -/
theorem chain_state (C : Set (State b y)) (c : C.Nonempty) (ch : IsChain (· ≤ ·) C) :
    ∃ x : State b y, (∀ v ∈ C, v ≤ x) ∧ x.dom = ⨆ v : C, v.val.dom := by
  let U := ⨆ v : C, v.val.dom
  have h : ∀ v ∈ C, v.dom ≤ U := fun v p => le_iSup (fun i : C => i.val.dom) ⟨v,p⟩
  have cov : ∀ t (z : K.obj t), z ∈ U.obj t → ∃ v ∈ C, z ∈ v.dom.obj t := by
    intro t z e
    unfold U at e
    rw [Subpresheaf.iSup_obj] at e
    obtain ⟨v,p⟩ := Set.mem_iUnion.mp e
    exact ⟨v.val,v.property,p⟩
  let r : Rule (localOut b y U) :=
    ⟨fun _ m => (combine c ch h cov m).choose,fun _ m => (combine c ch h cov m).choose_spec.1⟩
  exact ⟨⟨U,r⟩,fun v p => ⟨h _ p,fun _ m => (combine c ch h cov m).choose_spec.2 ⟨v,p⟩⟩,rfl⟩

def Full (b y : ConeData d 0) (U : K.Subcomplex) := Nonempty (Rule (localOut b y U))

variable [SSet.Quasicategory S]

theorem chain (D : Set K.Subcomplex) (inh : D.Nonempty) (ch : IsChain (· ≤ ·) D)
    (sol : ∀ W ∈ D, Full b y W) : Full b y (sSup D) := by
  let E : Set (State b y) := {u | u.dom ≤ sSup D ∧ ∀ W ∈ D, W ≤ u.dom ∨ u.dom ≤ W}
  have closed : ∀ C ⊆ E, IsChain (· ≤ ·) C → ∀ x ∈ C, ∃ v ∈ E, ∀ w ∈ C, w ≤ v := by
    intro C e l x m
    obtain ⟨v,k,p⟩ := chain_state C ⟨x,m⟩ l
    refine ⟨v,⟨?_,?_⟩,k⟩
    · rw [p]
      exact iSup_le (fun i => (e i.property).1)
    intro W r
    by_cases g : W ≤ v.dom
    · exact Or.inl g
    right
    rw [p]
    exact iSup_le fun i => ((e i.property).2 W r).resolve_left
      (fun f => g (f.trans (dom_le (k _ i.property))))
  obtain ⟨w,r⟩ := inh
  obtain ⟨a⟩ := sol _ r
  have hw : (⟨w,a⟩ : State b y) ∈ E := by
    refine ⟨le_sSup r,fun V p => ?_⟩
    by_cases f : V = w
    · exact Or.inl f.le
    exact ch p r f
  obtain ⟨u,_,t⟩ := zorn_le_nonempty₀ E closed _ hw
  have he : sSup D = u.dom := by
    apply le_antisymm _ t.1.1
    apply sSup_le
    intro V m
    rcases t.1.2 V m with l|l
    · exact l
    obtain ⟨v⟩ := sol V m
    obtain ⟨s,hs⟩ := v.lift u.rule (Viable.restriction (b:=b) (y:=y) l)
    have hv : (⟨V,s⟩ : State b y) ∈ E := by
      refine ⟨le_sSup m,fun L q => ?_⟩
      by_cases f : L = V
      · exact Or.inl f.le
      exact ch q m f
    exact dom_le (t.2 hv ⟨l,hs⟩)
  rw [he]
  exact ⟨u.rule⟩

end GLCFoundations.ApexFill
