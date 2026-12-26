import GLCFullFinalNested
import GLCFullFinalWalkTest

/-! Factor the signed example through the nonempty-support row. -/
open CategoryTheory Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
namespace GLCFoundations.FullFinal.Nested.Check
open CoherentNerve Cocones PathExtension EndpointPath FiniteSubcomplex
open Envelope (index)
open Poset (shape)
open FieldStages.Weights
open scoped FieldStages.Weights Classical
open Test
open FullFinal.Frame (other movie start finish)
attribute [local instance high] Preorder.smallCategory
attribute [local instance] Test.filtered Test.full Test.final

def middle : Set Index := {p | 1 ≤ p.2.card}
theorem incl {x : Index} (h : x ∈ large) : x ∈ middle :=
  le_trans (by decide : 1 ≤ (3 : ℕ)) h
abbrev inner : large →o middle := ⟨fun x => ⟨x.val,incl x.property⟩,fun _ _ h => h⟩
abbrev outer : middle →o Index := ⟨Subtype.val,fun _ _ h => h⟩

theorem proper : (∃ x : middle, ∀ y, inner y ≠ x) ∧ (∀ x, outer x ≠ ⊥) := by
  constructor
  · let t : Stage := {∅}
    have c : t.card = 1 := Finset.card_singleton _
    refine ⟨⟨(0,t),c.ge⟩,fun y e => ?_⟩
    have k : y.val.2.card = t.card := congrArg (fun a : middle => a.val.2.card) e
    have p : 3 ≤ y.val.2.card := y.property
    omega
  intro x h
  have l : x.val.2 = ∅ := congrArg Prod.snd h
  have g : 1 ≤ x.val.2.card := x.property
  rw [l,Finset.card_empty] at g
  omega

theorem filteredMiddle : IsFiltered middle where
  nonempty := by
    obtain ⟨s,h,_⟩ := cofinal ⊥
    exact ⟨⟨s,incl h⟩⟩
  cocone_objs a b := by
    obtain ⟨c,h,t⟩ := cofinal (a.val ⊔ b.val)
    exact ⟨⟨c,incl h⟩,homOfLE (le_sup_left.trans t),homOfLE (le_sup_right.trans t),trivial⟩
  cocone_maps := fun _ Y _ _ => ⟨Y,𝟙 _,Subsingleton.elim _ _⟩
theorem fullInner : inner.monotone.functor.Full where
  map_surjective := fun y => ⟨homOfLE (leOfHom y),Subsingleton.elim _ _⟩
theorem fullOuter : outer.monotone.functor.Full where
  map_surjective := fun y => ⟨homOfLE (leOfHom y),Subsingleton.elim _ _⟩
attribute [local instance] filteredMiddle fullInner fullOuter

theorem finalInner : inner.monotone.functor.Final := by
  apply (Functor.final_iff_of_isFiltered _).mpr
  refine ⟨?_,fun {_ c} _ _ => ⟨c,𝟙 _,Subsingleton.elim _ _⟩⟩
  intro p
  obtain ⟨q,u,t⟩ := cofinal p.val
  exact ⟨⟨q,u⟩,⟨homOfLE t⟩⟩
theorem finalOuter : outer.monotone.functor.Final := by
  apply (Functor.final_iff_of_isFiltered _).mpr
  refine ⟨?_,fun {_ c} _ _ => ⟨c,𝟙 _,Subsingleton.elim _ _⟩⟩
  intro p
  obtain ⟨q,u,t⟩ := cofinal p
  exact ⟨⟨q,incl u⟩,⟨homOfLE t⟩⟩
attribute [local instance] finalInner finalOuter

theorem factor : index inner ≫ index outer = index row := rfl

abbrev D₀ := exampleAt 1

set_option maxHeartbeats 370000 in
/-- First transport the signed walk in field complexes. Then compare
its image under each perfect probe with independent successive lifts
in spaces through supports of sizes ≥ 3, ≥ 1 and ≥ 0. -/
theorem signedTransport :
    ∃ (x : ConeData D₀ 0) (w : under D₀ ⟶ under movie) (m : under D₀ ⟶ under other),
      IsColimitVertex D₀ x ∧ IsColimitVertex other (m.app _ x) ∧
      w ≫ restrict _ start = cut (index row) D₀ ∧
      w ≫ restrict _ finish = m ≫ cut (index row) other ∧
      ∀ A : Ch ℚ, PerfectNerve.Good A →
        let p := Spaces.toSpaces A
        let a := (m ≫ cut (index inner ≫ index outer) other) ≫ Spaces.push p (index inner ≫ index outer ≫ other)
        ∃ (y : under D₀ ⟶ under (index outer ≫ other ≫ p))
          (z : under D₀ ⟶ under (other ≫ p)) (H : under D₀ ⊗ I ⟶ under (other ≫ p)),
          y ≫ cut (index inner) _ = a ∧ z ≫ cut (index outer) _ = y ∧
          IsColimitVertex (other ≫ p) (Spaces.applyCone p (m.app _ x)) ∧
          IsColimitVertex (other ≫ p) (z.app _ x) ∧
          endpoint _ 0 ≫ H = m ≫ Spaces.push p other ∧ endpoint _ 1 ≫ H = z ∧
          H ≫ cut (index inner ≫ index outer) _ = hold _ ≫ a ∧
          H ≫ target _ = hold _ ≫ m ≫ target other ≫ p := by
  letI : SSet.Quasicategory (ambient ℚ) := mappingNerve_quasicategory ℚ
  letI := Spaces.quasicategory.{0}
  obtain ⟨x,_,hx,hp⟩ := original 1
  obtain ⟨w,m,l,r,_,_,v⟩ := viaWalk (d := D₀) (e := other) (ofFinal row) (ofFinal row) start finish
  refine ⟨x,w,m,hx,(v x).1.mpr hx,l,r,fun A h => ?_⟩
  let p := Spaces.toSpaces A
  obtain ⟨y,z,u,s,q,H,c,b,k,a⟩ := afterProbe (e := other) inner outer p m (m ≫ cut (index inner ≫ index outer) other) rfl
  have good := ((v x).2 p).mpr (hp A h)
  exact ⟨y,z,H,u,s,good,(q x).mp good,c,b,k,a⟩

end GLCFoundations.FullFinal.Nested.Check
