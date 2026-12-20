import GLCCommaFinalDetect
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.ReturnWindow
open scoped Classical
open Ladder (ArrowCode tag)
open Ladder.Window (nodes src dst)
open CoherentNerve CoherentNerve.Cocones FilteredField
open CommaFinal (act)
open Cylinder (Witness)
variable {J : Type u} [SmallCategory J] {o : J} {S T : SSet.{u+1}}

/-- A condition on individual arrows from a given object. -/
def Extendible (P : ∀ i : J, (o ⟶ i) → Prop) :=
  ∀ (i : J) (f : o ⟶ i), ∃ (j : J) (g : i ⟶ j), P j (f ≫ g)

abbrev Labels (J : Type u) [SmallCategory J] := ArrowCode J × ℕ
abbrev Batch (J : Type u) [SmallCategory J] := Finset (Labels J)

variable {P : ∀ i : J, (o ⟶ i) → Prop}

structure Window (P : ∀ i : J, (o ⟶ i) → Prop) where
  arrows : Finset (ArrowCode J)
  root : o ∈ nodes arrows
  apex : J
  toApex : ∀ i ∈ nodes arrows, i ⟶ apex
  commute : ∀ {i j} (f : i ⟶ j) (e : tag f ∈ arrows),
    f ≫ toApex j (dst arrows e) = toApex i (src arrows e)
  marked : P apex (toApex o root)

def record (v : Window P) : Finset (ArrowCode J) :=
  insert (tag (𝟙 v.apex)) (Set.finite_range
    (fun i : ↥(nodes v.arrows) => tag (v.toApex i.val i.property))).toFinset

variable [IsFiltered J] (h : Extendible P)

include h in
theorem complete (b : Finset (ArrowCode J)) : ∃ v : Window P, b ⊆ v.arrows := by
  let w := insert (tag (𝟙 o)) b
  have r : o ∈ nodes w := src w (f:=𝟙 o) (Finset.mem_insert_self _ _)
  obtain ⟨j,g,l⟩ := h _ (Ladder.Window.leg w r)
  refine ⟨⟨w,r,j,fun i e => Ladder.Window.leg w e ≫ g,?_,l⟩,Finset.subset_insert _ _⟩
  intro i k f e
  rw [← assoc,Ladder.Window.commute w f e]

include h in
theorem enlarge (s : Batch J) (g : ∀ r ⊂ s, Window P) :
    ∃ v : Window P, s.image Prod.fst ⊆ v.arrows ∧
      ∀ r (e : r ⊂ s), record (g r e) ⊆ v.arrows := by
  haveI : Finite {r : Batch J // r ⊂ s} := by
    apply Finite.of_injective (fun r : {r : Batch J // r ⊂ s} =>
      (⟨r.val,Finset.mem_powerset.mpr r.property.1⟩ : ↥s.powerset))
    exact fun _ _ l => Subtype.ext (congrArg (fun x : ↥s.powerset => x.val) l)
  let v := fun r : {r : Batch J // r ⊂ s} => record (g r.val r.property)
  let w := (Set.finite_range v).toFinset
  obtain ⟨x,a⟩ := complete h (s.image Prod.fst ∪ w.biUnion id)
  refine ⟨x,Finset.subset_union_left.trans a,fun r e _ f => a (Finset.mem_union_right _ ?_)⟩
  exact Finset.mem_biUnion.mpr ⟨v ⟨r,e⟩,(Set.Finite.mem_toFinset _).mpr ⟨⟨r,e⟩,rfl⟩,f⟩

def build (h : Extendible P) : Batch J → Window P :=
  Finset.strongInduction (p:=fun _ : Batch J => Window P) fun s g => (enlarge h s g).choose

theorem spec (s : Batch J) : s.image Prod.fst ⊆ (build h s).arrows ∧
    ∀ r ⊂ s, record (build h r) ⊆ (build h s).arrows := by
  have e : build h s = (enlarge h s (fun r _ => build h r)).choose :=
    Finset.strongInduction_eq (p:=fun _ : Batch J => Window P) (fun s g => (enlarge h s g).choose) s
  rw [e]
  exact (enlarge h s (fun r _ => build h r)).choose_spec

end GLCFoundations.ReturnWindow
