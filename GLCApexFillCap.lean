import GLCApexFillAlgebra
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


open Rungs (Cell FiniteCones)
open Neighborhood
variable [SSet.Quasicategory K] (h : FiniteCones K) (c : EndCap (𝟙 K))

omit [SSet.Quasicategory K] in
def tags (U : K.Subcomplex) : Option (Cell (U : SSet)) → Cell K
  | none => ⟨0,c.top⟩
  | some ⟨n,x⟩ => ⟨n+1,c.add x.val⟩

def run (U : K.Subcomplex) : ℕ → K.Subcomplex
  | 0 => U
  | n+1 => nextStage h (run U n) ⊔ spanCells (tags c (run U n))

theorem grows (U : K.Subcomplex) : Monotone (run h c U) :=
  monotone_nat_of_le_succ fun _ => le_sup_of_le_left (increase _ _)

abbrev closed (U : K.Subcomplex) := ⨆ i, run h c U i

theorem adds (U : K.Subcomplex) (i : ℕ) :
    nextStage h (run h c U i) ≤ closed h c U :=
  le_trans (show _ ≤ run h c U (i+1) from le_sup_left) (le_iSup _ _)

theorem tag (U : K.Subcomplex) (i : ℕ) (j : Option (Cell (run h c U i : SSet))) :
    (tags c _ j).2 ∈ (closed h c U).obj (op ⦋(tags c _ j).1⦌) := by
  have a : spanCells (tags c (run h c U i)) ≤ run h c U (i+1) := le_sup_right
  exact (a.trans (le_iSup _ _)) _ (contains _ j)

def capWindow (i : Window K) : Window K := by
  refine ⟨closed h c i.val,core_count (sup_count _ ?_),?_,?_⟩
  · intro n
    induction n with
    | zero => exact all_cells i.property.1
    | succ n ih =>
      letI := ih
      let a := nextStage h (run h c i.val n)
      let b := spanCells (tags c (run h c i.val n))
      let p := fun j : Bool => if j then a else b
      have e : (⨆ j, p j) = run h c i.val (n+1) := by
        rw [iSup_bool_eq]; rfl
      rw [← e]
      apply sup_count p
      intro j
      cases j
      · exact span_count (tags c (run h c i.val n))
      exact next_count h _ ih
  · constructor
    intro n j f l r
    obtain ⟨m,g,e⟩ := Neighborhood.stage _ (grows h c i.val) (sub_simplex _) f
    obtain ⟨z,hz⟩ := fill_in h (adds h c i.val m) ⟨n,j,l,r,g⟩
    exact ⟨z,e.symm.trans hz⟩
  intro L q f
  obtain ⟨m,g,e⟩ := Neighborhood.stage _ (grows h c i.val) q f
  obtain ⟨s,b,w⟩ := finite_image q g
  obtain ⟨v⟩ := cone_in h (adds h c i.val m) s
  rw [← e,← w,assoc]
  exact ⟨along v b⟩

def within (i : Window K) : EndCap (𝟙 ((capWindow h c i).val : SSet)) := by
  let U := (capWindow h c i).val
  apply inside (B:=U) (along c U.ι)
  · exact tag h c i.val 0 none
  intro n x
  have y : x.val ∈ (closed h c i.val).obj (op ⦋n⦌) := x.property
  unfold closed at y
  rw [Subpresheaf.iSup_obj] at y
  obtain ⟨j,e⟩ := Set.mem_iUnion.mp y
  exact tag h c i.val j (some ⟨n,⟨x.val,e⟩⟩)

theorem cofinal [SSet.Quasicategory S] (n : ChartColimit.Normal c) (d : K ⟶ S)
    (p : FiniteCones K) :
    Frequent (fun i : Window K => IsColimitVertex _ (seen i.val (c.baseCone d))) := by
  intro i
  have a : ChartColimit.Normal (within p c i) :=
    ⟨Subtype.ext n.unit,fun x => Subtype.ext (n.twice x.val)⟩
  exact ⟨capWindow p c i,show i.val ≤ closed p c i.val from le_iSup (run p c i.val) 0,
    ChartColimit.terminal_colimit a ((capWindow p c i).val.ι ≫ d)⟩


end GLCFoundations.ApexFill
