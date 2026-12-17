import GLCSumRight
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)

variable {T} {v : (ambient k) _⦋0⦌}

def asVertex (x : Cell v X) (h : v = point T) : (rightMaps k T X) _⦋0⦌ :=
  ⟨x.val,simplicialNerveVertices.injective x.base,
    simplicialNerveVertices.injective ((x.node (first 0)).trans
      (congrArg (fun z => z.obj (pt (first 0))) h))⟩

theorem via_vertex (j : J) (x : Cell v (total F)) (h : v = point T) :
    (project F T j).app _ (asVertex x h) = asVertex (Cell.via (inj F j) x) h := by
  subst v
  refine Eq.trans ?_ (Right.write_read (X := F j) (Y := T) (asVertex (Cell.via (inj F j) x) rfl))
  apply congrArg Right.write
  apply Family.ext
  funext i
  have e : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst i
  apply NatTrans.ext
  funext t b
  exact (Cell.via_read (inj F j) x (first 0) b).symm

abbrev targetAt (v : (full F) _⦋0⦌) := v.tip.obj (pt (first 0))
theorem target_eq (v : (full F) _⦋0⦌) : v.tip = point (targetAt F v) :=
  simplicialNerveVertices.injective rfl

def legs (v : (full F) _⦋0⦌) : (tuple F (targetAt F v)) _⦋0⦌ :=
  fun j => asVertex (piece F v j) (target_eq F v)

abbrev joint (v : (full F) _⦋0⦌) : (rightMaps k (targetAt F v) (total F)) _⦋0⦌ :=
  asVertex (singleCell (gatherAt F v)) ((packed_tip _).trans (target_eq F v))

theorem joined (v : (full F) _⦋0⦌) :
    (compare F (targetAt F v)).app _ (joint F v) = legs F v := by
  let x := Cell.together F (piece F v)
  have e : joint F v = asVertex x (target_eq F v) := Subtype.ext (packed x)
  rw [e]
  funext j
  change (project F _ j).app _ _ = _
  rw [via_vertex]
  unfold x
  rw [Cell.together_via]
  rfl

end GLCFoundations.FieldStages.Weights.Sums
