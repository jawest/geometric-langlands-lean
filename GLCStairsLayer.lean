import GLCLadderTest
import GLCCappedProduct
import GLCChartColimitIndex
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.Stairs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m : ℕ}

variable {J : Type u} [SmallCategory J] [IsFiltered J] [CountableCategory J]
open Ladder.Window
abbrev win (J : Type u) [SmallCategory J] [IsFiltered J] [CountableCategory J] :=
  Ladder.stage (Ladder.listing J)

abbrev top (J : Type u) [SmallCategory J] [IsFiltered J] [CountableCategory J]
    (r : ℕ) : J × ℕ := ((Ladder.sequence J).obj r,r)

variable (r : ℕ) {x y : J × ℕ}

def Inside (x : J × ℕ) := x = top J r ∨ x.2 < r ∧ x.1 ∈ nodes (win J r)

def toTop (p : Inside r x) : x ⟶ top J r :=
  if e : x = top J r then eqToHom e
  else (leg _ ((p.resolve_left e).2), homOfLE (p.resolve_left e).1.le)

theorem top_id (p : Inside r (top J r)) : toTop r p = 𝟙 _ := dif_pos rfl

theorem old (p : Inside r x) (h : x.2 < r) (b : x.1 ∈ nodes (win J r)) :
    (toTop r p).1 = leg _ b := by
  have v : x ≠ top J r := fun e => Nat.ne_of_lt h (congrArg Prod.snd e)
  rw [toTop,dif_neg v]

def Good (f : x ⟶ y) :=
  (y = top J r ∨ Ladder.tag f.1 ∈ win J r) ∧
  ∀ (a : Inside r x) (b : Inside r y), f ≫ toTop r b = toTop r a

theorem own (p : Inside r x) : Good r (toTop r p) :=
  ⟨Or.inl rfl,fun a b => by rw [top_id,comp_id]⟩

theorem coded (f : x ⟶ y) (h : y.2 < r) (b : Ladder.tag f.1 ∈ win J r) :
    Good r f := by
  refine ⟨Or.inr b,fun a d => Prod.ext ?_ (Subsingleton.elim _ _)⟩
  change f.1 ≫ (toTop r d).1 = (toTop r a).1
  rw [old r d h (dst _ b),old r a (lt_of_le_of_lt (leOfHom f.2) h) (src _ b)]
  exact commute _ _ b

theorem advance (p : Inside r x) : x.2 < r+1 ∧ x.1 ∈ nodes (win J (r+1)) ∧
    Ladder.tag (toTop r p).1 ∈ win J (r+1) := by
  rcases p with e|⟨h,b⟩
  · subst x
    refine ⟨Nat.lt_succ_self _,apex _ _,?_⟩
    rw [top_id]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have g := keep (win J r) (Ladder.listing J r) b
  refine ⟨by omega,src _ g,?_⟩
  rw [old r _ h b]
  exact g

theorem preserve (a : Inside r x) (b : Inside r y) (f : x ⟶ y) (h : Good r f) :
    Good (r+1) f := by
  apply coded _ _ (advance r b).1
  rcases h.1 with e|e
  · subst y
    have k := h.2 a b
    rw [top_id,comp_id] at k
    rw [k]
    exact (advance r a).2.2
  exact retain _ _ e

def layer (J : Type u) [SmallCategory J] [IsFiltered J] [CountableCategory J]
    (r : ℕ) : (shape (J × ℕ)).Subcomplex where
  obj _ := {a | (∀ j, Inside r (a.down.obj j)) ∧
    ∀ j k (f : j ⟶ k), Good r (a.down.map f)}
  map _ := fun _ h => ⟨fun _ => h.1 _,fun _ _ _ => h.2 _ _ _⟩

theorem nested : Monotone (layer J) :=
  monotone_nat_of_le_succ fun r _ _ h =>
    ⟨fun j => Or.inr ⟨(advance r (h.1 j)).1,(advance r (h.1 j)).2.1⟩,
      fun j k f => preserve _ (h.1 j) (h.1 k) _ (h.2 j k f)⟩

end GLCFoundations.Stairs
