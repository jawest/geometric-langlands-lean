import GLCStairsLayer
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

def tower (J : Type u) [SmallCategory J] [IsFiltered J] [CountableCategory J] :
    Tower (shape (J × ℕ)) where
  dom := layer J
  mono := nested
  exhaust t x := by
    let L := Idx t.unop.len
    let c : Ar L → Ladder.ArrowCode J := fun e => Ladder.tag (x.down.map e.2.2).1
    choose b h using fun e => Ladder.hits (Ladder.onto J) (c e)
    obtain ⟨s,hs⟩ := (Set.finite_range b).bddAbove
    obtain ⟨t,ht⟩ := (Set.finite_range fun i => (x.down.obj i).2).bddAbove
    let r := max s (t+1)
    have time (j) : (x.down.obj j).2 < r :=
      lt_of_le_of_lt (ht (Set.mem_range_self j)) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    have mark (i j) (f : i ⟶ j) : Ladder.tag (x.down.map f).1 ∈ win J r :=
      h ⟨i,j,f⟩ _ ((hs (Set.mem_range_self ⟨i,j,f⟩)).trans (le_max_left _ _))
    exact ⟨r,fun j => Or.inr ⟨time j,src _ (mark j j (𝟙 _))⟩,
      fun i j f => coded _ _ (time j) (mark i j f)⟩

variable (r : ℕ)

def word (x : (layer J r : SSet) _⦋n⦌) : Patch (J × ℕ) n :=
  ⟨x.val.down,top J r,fun i => toTop r (x.property.1 i),
    fun i j f => (x.property.2 i j f).2 _ _⟩

theorem cast_good {x y a b : J × ℕ} {f : a ⟶ b}
    (g : Good r f) (u : x = a) (v : y = b) :
    Good r (eqToHom u ≫ f ≫ eqToHom v.symm) := by
  subst a b
  simpa using g

theorem unit : Good r (𝟙 (top J r)) :=
  ⟨.inl rfl,fun _ _ => id_comp _⟩

theorem inside (x : (layer J r : SSet) _⦋n⦌) :
    (ULift.up (word r x).word : (shape (J × ℕ)) _⦋n+1⦌) ∈ (layer J r).obj _ := by
  let p := word r x
  constructor
  · intro i
    change Inside r (p.node i)
    by_cases a : i.val < n+1
    · rw [p.old a];exact x.property.1 _
    rw [p.last a];exact Or.inl rfl
  intro i j f
  change Good r (p.extend f)
  rw [Patch.extend]
  split
  next h =>
    dsimp only
    exact cast_good _ (x.property.2 _ _ _) (p.old (lt_of_le_of_lt (show i.val ≤ j.val from leOfHom f) h)) (p.old h)
  next b =>
    split
    next a =>
      rw [assoc]
      exact cast_good _ (own r (x.property.1 _)) (p.old a) (p.last b)
    next a =>
      simpa only [id_comp] using cast_good r (unit (J:=J) r)
        (p.last (i:=i) a) (p.last (i:=j) b)

def cap (J : Type u) [SmallCategory J] [IsFiltered J] [CountableCategory J] (r : ℕ) :
    EndCap (𝟙 (layer J r : SSet)) where
  top := ⟨vertex (top J r),fun _ => Or.inl rfl,fun _ _ _ => unit _⟩
  add x := ⟨_,inside r x⟩
  head x := Subtype.ext (ULift.ext _ _ (word r x).first)
  tail x := Subtype.ext (ULift.ext _ _ (word r x).tip_eq)
  pull f x := Subtype.ext (ULift.ext _ _ ((word r x).pull_word f))

end GLCFoundations.Stairs
