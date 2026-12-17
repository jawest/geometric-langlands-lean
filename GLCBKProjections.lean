import GLCBKFlags

/-! # Products of cells in the actual tower, on underlying simplicial sets -/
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

abbrev Idx (X : CochainComplex (ModuleCat.{u} k) ℤ) := (Finset (vectors X))ᵒᵖ
abbrev spaces := tower T X ⋙ forgetToSSet k
abbrev strictCone : Cone (spaces T X) :=
  (forgetToSSet k).mapCone ((maps T).mapCone (splitCocone X).op)
abbrev whole := Mapping.Space (model X) T
abbrev coord (j : vectors X) := Mapping.Space (cell X j) T
abbrev proj (j : vectors X) : whole T X ⟶ coord T X j :=
  underlyingMap (restrict k T (attach X j))

abbrev part (s : Idx X) (j : s.unop) : (spaces T X).obj s ⟶ coord T X j.val :=
  underlyingMap (restrict k T (leg (cell X) s.unop j))

theorem part_inc (s : Idx X) (j : s.unop) :
    (strictCone T X).π.app s ≫ part T X s j = proj T X j.val := by
  change underlyingMap ((maps T).map (Mapping.inc X s.unop).op) ≫ _ = _
  rw [maps_restrict]
  exact congrArg (fun f => underlyingMap f) (cell_at T X s.unop j)

theorem part_map {s r : Idx X} (f : s ⟶ r) (j : r.unop) :
    (spaces T X).map f ≫ part T X r j =
      part T X s ⟨j.val,leOfHom f.unop j.property⟩ := by
  change underlyingMap ((maps T).map ((stages X).map f.unop).op) ≫ _ = _
  rw [maps_restrict]
  have eq := restrict_comp T (leg (cell X) r.unop j) ((stages X).map f.unop)
  rw [show leg (cell X) r.unop j ≫ (stages X).map f.unop = _ from
    transition (cell X) f.unop j] at eq
  exact congrArg (fun a => underlyingMap a) eq

abbrev parts (s : Idx X) := family (cell X) s.unop
abbrev partLimit (s : Idx X) :=
  forgetLimit (familyLimit T (coproductIsCoproduct (parts X s)))

theorem part_ext {S : SSet.{u}} (s : Idx X) {f g : S ⟶ (spaces T X).obj s}
    (h : ∀ j, f ≫ part T X s j = g ≫ part T X s j) : f = g := by
  refine (partLimit T X s).hom_ext ?_
  intro j
  exact h j.as

def joinParts {S : SSet.{u}} (s : Idx X) (z : ∀ j : s.unop, S ⟶ coord T X j.val) :
    S ⟶ (spaces T X).obj s :=
  (partLimit T X s).lift { pt := S, π := Discrete.natTrans (fun j => z j.as) }

theorem joinParts_proj {S : SSet.{u}} (s : Idx X)
    (z : ∀ j : s.unop, S ⟶ coord T X j.val) (j : s.unop) :
    joinParts T X s z ≫ part T X s j = z j :=
  (partLimit T X s).fac { pt := S, π := Discrete.natTrans (fun j => z j.as) } ⟨j⟩

end GLCFoundations.FieldStages.BK
