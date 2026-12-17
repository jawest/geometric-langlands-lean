import GLCBKProjections

/-! # Decomposition by singleton restrictions

This calculation works for any weight P, in particular for the
overcategory nerves tensored with a parameter simplex.
-/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {k : Type u} [Field k] (T X : CochainComplex (ModuleCat.{u} k) ℤ)
variable {m n t : SimplexCategoryᵒᵖ}
variable {P Q : Idx X ⥤ SSet.{u}}

abbrev atom (j : vectors X) : Idx X := op {j}
abbrev member (j : vectors X) : (atom X j).unop := ⟨j,Finset.mem_singleton_self _⟩
abbrev toAtom (s : Idx X) (j : s.unop) : s ⟶ atom X j.val :=
  (homOfLE (Finset.singleton_subset_iff.mpr j.property)).op

def read (x : P ⟶ spaces T X) (j : vectors X) : P.obj (atom X j) ⟶ coord T X j :=
  x.app (atom X j) ≫ part T X _ (member X j)

theorem read_pre (a : Q ⟶ P) (x : P ⟶ spaces T X) (j : vectors X) :
    read T X (a ≫ x) j = a.app (atom X j) ≫ read T X x j := assoc _ _ _

theorem at_cell (x : P ⟶ spaces T X) (s : Idx X) (j : s.unop) :
    x.app s ≫ part T X s j = P.map (toAtom X s j) ≫ read T X x j.val := by
  rw [read,← assoc,x.naturality,assoc,part_map]

theorem read_ext {x y : P ⟶ spaces T X}
    (h : ∀ j, read T X x j = read T X y j) : x = y := by
  apply NatTrans.ext
  funext s
  apply part_ext T X s
  intro j
  rw [at_cell,at_cell,h]

def pack (z : ∀ j, P.obj (atom X j) ⟶ coord T X j) : P ⟶ spaces T X where
  app s := joinParts T X s (fun j => P.map (toAtom X s j) ≫ z j.val)
  naturality := by
    intro s r f
    apply part_ext T X r
    intro j
    rw [assoc,joinParts_proj,assoc,part_map,joinParts_proj,← assoc,← P.map_comp]
    congr 2

theorem read_pack (z : ∀ j, P.obj (atom X j) ⟶ coord T X j) (j : vectors X) :
    read T X (pack T X z) j = z j := by
  unfold read
  change joinParts T X _ _ ≫ _ = _
  rw [joinParts_proj,show toAtom X (atom X j) (member X j) = 𝟙 _ from Subsingleton.elim _ _,
    P.map_id,id_comp]

def decompose (P : Idx X ⥤ SSet.{u}) :
    (P ⟶ spaces T X) ≃ (∀ j, P.obj (atom X j) ⟶ coord T X j) where
  toFun x := read T X x
  invFun z := pack T X z
  left_inv x := read_ext T X (fun j => read_pack T X (read T X x) j)
  right_inv z := funext (read_pack T X z)

end GLCFoundations.FieldStages.BK
