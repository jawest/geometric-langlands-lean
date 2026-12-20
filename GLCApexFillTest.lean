import GLCApexFillCap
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


/-- Use one rule even for raw matching families of maps on an arbitrary
parameter subcomplex. The answer respects every neighborhood inclusion
as an equality of maps and restricts to each prescribed face. -/
def response (F : WindowGlue.System K) (r : Rule F.sections) (A : P.Subcomplex)
    (m : ∀ i, (A : SSet) ⟶ F.obj i)
    (w : ∀ {i j} (h : i ≤ j), m j ≫ F.res h = m i) (i : Window K) : P ⟶ F.obj i :=
  r.fill A (F.pack m w) ≫ F.proj i

theorem compatible (F : WindowGlue.System K) (r : Rule F.sections) (A : P.Subcomplex)
    (m : ∀ i, (A : SSet) ⟶ F.obj i)
    (w : ∀ {i j} (h : i ≤ j), m j ≫ F.res h = m i) :
    (∀ i, A.ι ≫ response F r A m w i = m i) ∧
    (∀ i j (h : i ≤ j), response F r A m w j ≫ F.res h = response F r A m w i) := by
  constructor
  · intro i
    rw [response,← assoc,r.fixed]
    rfl
  intro i j h
  apply NatTrans.ext
  funext t x
  exact ((r.fill A (F.pack m w)).app t x).agree h

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)

theorem normal_support [Small.{u} (Rungs.Cell K)] [SSet.Quasicategory K]
    (h : Neighborhood.coneCondition K) {c : EndCap (𝟙 K)} (n : ChartColimit.Normal c)
    {k : Type u} [Field k] (D : K ⟶ ambient k) :
    letI := ApexSplit.filtered (ApexSplit.bounds h); Supported (ApexSplit.G D) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact support h (ChartColimit.terminal_colimit n D) (cofinal c n D (Rungs.join_iff.mpr h))

namespace Example

open Neighborhood.Example (wide filtered)
open WindowGlue.Example (D mixedAt mixed_ne piece separate same normal)
open RayCone.Example (cell)
open FiberCone.Cospan (line)
open FieldStages.Weights.Telescope.Compact.Example (line_good)
open ApexGlue.Example (plan)
open ApexSplit (tested applied)

attribute [local instance] ApexGlue.Example.wide_quasi ApexGlue.Example.small_wide

theorem supported :
    letI := ApexSplit.filtered (ApexSplit.bounds filtered); Supported (ApexSplit.G D) :=
  normal_support filtered normal D

/-- In the filled right mapping family itself, every parameter
retains both signed tracks on the common sheet. -/
theorem regression :
    (¬ Countable (Rungs.Core wide)) ∧ (¬ piece 1 ≤ piece 2) ∧ (¬ piece 2 ≤ piece 1) ∧
    ∃ (q : ConeData plan.apex 0) (z : ApexGlue.Joined plan q)
      (e : ConeData (tested line D) 1),
      IsColimitVertex D z.cone ∧ IsColimitVertex (tested line D) (applied line z) ∧
      (under (tested line D)).δ 1 e = applied line z ∧
      let b := (under (tested line D)).δ 0 e
      ∀ y : ConeData (tested line D) 0, ∃ r : Rule (WindowGlue.localMaps b y).sections,
        ∀ (P : SSet.{1}) (A : P.Subcomplex) (m : (A : SSet) ⟶ (WindowGlue.localMaps b y).sections),
          A.ι ≫ r.fill A m = m ∧ ∀ t (x : P.obj t),
            let F := WindowGlue.forgetEnds b y ((r.fill A m).app t x)
            (∀ u, mixedAt _ F 1 u = mixedAt _ F 2 u) ∧
            mixedAt _ F 1 (cell 1 1 0) ≠ mixedAt _ F 2 (cell 2 0 1) := by
  obtain ⟨q,z,e,_,hz,s,_,m,r⟩ := ApexSplit.assembly filtered D (A:=line) (line_good 0)
  have solve := simultaneous filtered (line_good 0) m supported
  refine ⟨Neighborhood.Example.uncountable,separate (by decide) (by decide),
    separate (by decide) (by decide),q,z,e,hz,r.mpr (fun y => (solve y).some.contracts),s,?_⟩
  intro b y
  obtain ⟨u⟩ := solve y
  exact ⟨u,fun _ _ _ => ⟨u.fixed _ _,fun _ _ => ⟨same _ _ 1 2,mixed_ne _⟩⟩⟩

end Example


end GLCFoundations.ApexFill
