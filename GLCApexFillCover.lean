import GLCApexFillBatches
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


variable [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)

def Frequent (B : Window K → Prop) := ∀ i, ∃ j, i ≤ j ∧ B j

include h in
theorem stage (B : Window K → Prop) (e : Frequent B) (s : Finset (Window K))
    (t : ∀ r ⊂ s, Window K) :
    ∃ j, B j ∧ (∀ i ∈ s, i ≤ j) ∧ ∀ r (hr : r ⊂ s), t r hr ≤ j := by
  haveI : Finite {r : Finset (Window K) // r ⊂ s} := by
    apply Finite.of_injective (fun r : {r : Finset (Window K) // r ⊂ s} =>
      (⟨r.val,Finset.mem_powerset.mpr r.property.1⟩ : ↥s.powerset))
    exact fun _ _ l => Subtype.ext (congrArg (fun x : ↥s.powerset => x.val) l)
  obtain ⟨U,u⟩ := Neighborhood.upper h (fun i : ↥s => i.val)
  obtain ⟨V,v⟩ := Neighborhood.upper h (fun i : {r : Finset (Window K) // r ⊂ s} =>
    t i.val i.property)
  obtain ⟨W,w⟩ := Neighborhood.upper h (fun i : Bool => if i then U else V)
  obtain ⟨j,l,k⟩ := e W
  exact ⟨j,k,fun i hi => (u ⟨i,hi⟩).trans ((show U ≤ W from w true).trans l),
    fun r hr => (v ⟨r,hr⟩).trans ((show V ≤ W from w false).trans l)⟩

def select (h : Neighborhood.coneCondition K) (B : Window K → Prop) (e : Frequent B) :=
  Finset.strongInduction (p:=fun _ : Finset (Window K) => Window K)
    fun s t => (stage h B e s t).choose

theorem spec (B : Window K → Prop) (e : Frequent B) (s : Finset (Window K)) :
    B (select h B e s) ∧ (∀ i ∈ s, i ≤ select h B e s) ∧
    ∀ r ⊂ s, select h B e r ≤ select h B e s := by
  have eq : select h B e s = (stage h B e s (fun r _ => select h B e r)).choose :=
    Finset.strongInduction_eq (p:=fun _ : Finset (Window K) => Window K)
      (fun s t => (stage h B e s t).choose) s
  rw [eq]
  exact (stage h B e s (fun r _ => select h B e r)).choose_spec

variable [SSet.Quasicategory S]

include h in
theorem cover (e : Frequent (fun i : Window K => Full b y i.val)) : Full b y ⊤ := by
  let B := fun i : Window K => Full b y i.val
  let f := fun s => (select h B e s).val
  have m : Monotone f := by
    intro s t a
    by_cases l : s = t
    · rw [l]
    exact (spec h B e t).2.2 s (lt_of_le_of_ne a l)
  have top : (⨆ s, f s) = ⊤ := by
    apply top_unique
    rw [← Neighborhood.union_eq h]
    exact iSup_le fun i => le_trans
      (show i.val ≤ f {i} from (spec h B e {i}).2.1 i (Finset.mem_singleton_self i))
      (le_iSup f {i})
  rw [← top]
  exact finiteUnion _ chain f m (fun s => (spec h B e s).1)

omit [SSet.Quasicategory S] [SSet.Quasicategory K] in
theorem finish (u : Full b y ⊤) : Nonempty (Rule (Out b y)) := by
  obtain ⟨r⟩ := u
  let U := (⊤ : K.Subcomplex)
  let f : K ⟶ (U : SSet) := {
    app _ x := ⟨x,trivial⟩
    naturality _ _ _ := rfl }
  let R := restrict (d := U.ι ≫ d) f (show f ≫ U.ι ≫ d = d from rfl)
  exact ⟨⟨fun A m => r.fill A (m ≫ cut U b y) ≫ Maps.act R _ _,
    fun _ _ => by rw [← assoc,r.fixed];rfl⟩⟩


end GLCFoundations.ApexFill
