import GLCSumSlice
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

def gatherAt (x : ConeData (diagram F) n) : ConeData (one (total F)) n :=
  singlePack (Cell.together F (piece F x))

theorem gather_expand (x : ConeData (one (total F)) n) :
    gatherAt F (expandAt F x) = x := by
  apply read_inj
  unfold gatherAt
  rw [packed]
  change _ = (singleCell x).val
  apply congrArg (fun v : Cell x.tip (total F) => v.val)
  apply Cell.unique F
  intro j
  rw [Cell.together_via]
  exact piece_spread F (fun j => Cell.via (inj F j) (singleCell x)) j

theorem expand_congr (x : ConeData (one (total F)) n) (y : Cell a (total F))
    (h : x.tip = a) (e : Cocones.read x = y.val) :
    expandAt F x = spread F a (fun j => Cell.via (inj F j) y) := by
  subst a
  have t : singleCell x = y := Cell.ext e
  unfold expandAt
  rw [t]

theorem expand_gather (x : ConeData (diagram F) n) :
    expandAt F (gatherAt F x) = x := by
  let y := Cell.together F (piece F x)
  refine (expand_congr F _ y (packed_tip y) (packed y)).trans ?_
  exact (congrArg (spread F x.tip) (funext (Cell.together_via F (piece F x)))).trans
    (spread_piece F x)

/-- An isomorphism of the full cocone simplicial sets, including all
coherences and all variable apexes. -/
def sliceIso : under (one (total F)) ≅ full F where
  hom := expand F
  inv := {
    app _ := gatherAt F
    naturality := by
      intro t s φ
      funext x
      apply Function.LeftInverse.injective
        (show Function.LeftInverse (gatherAt F (n := s.unop.len)) (expandAt F) from gather_expand F)
      change expandAt F (gatherAt F (ConeData.pull _ x)) = expandAt F (ConeData.pull _ _)
      rw [expand_gather,expand_pull,expand_gather] }
  hom_inv_id := by apply NatTrans.ext;funext t x;exact gather_expand F x
  inv_hom_id := by apply NatTrans.ext;funext t x;exact expand_gather F x

abbrev canonical : (full F) _⦋0⦌ :=
  (sliceIso F).hom.app _ (lastCone (one (total F)))

theorem canonical_target : (targetMap F).app _ (canonical F) = point (total F) := by
  change (target (one (total F))).app _ (lastCone _) = _
  rw [lastCone_vertex,one,Equiv.apply_symm_apply,
    show SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ from
      by ext i : 3;exact Subsingleton.elim (α := Fin 1) _ _,op_id,FunctorToTypes.map_id_apply]

theorem colimit : IsColimitVertex (diagram F) (canonical F) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact (Cones.initial_iff (sliceIso F) (lastCone _)).mp (simplex_colimit _)

end GLCFoundations.FieldStages.Weights.Sums
