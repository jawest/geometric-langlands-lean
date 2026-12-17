import GLCTransferLeg
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}
open Span.Under hiding under target

variable {d : K ⟶ S} {z w : ConeData d 0} {a b : ConeData d 1}

theorem top_round (h : IsColimitVertex d z)
    (i : (under d).δ 1 a = z) (j : (under d).δ 0 a = w)
    (l : (under d).δ 1 b = w) (r : (under d).δ 0 b = z) :
    Ho.gen (topEdge i j) ≫ Ho.gen (topEdge l r) = 𝟙 _ := by
  let f : Cylinder.corner (under d) z ⟶ Cylinder.corner (under d) w := ⟨a,i,j⟩
  let g : Cylinder.corner (under d) w ⟶ Cylinder.corner (under d) z := ⟨b,l,r⟩
  have e := h.ho.hom_ext (Ho.gen f ≫ Ho.gen g) (𝟙 _)
  have u := congrArg (SSet.hoFunctor.map (target d)).map e
  rw [Functor.map_comp,CategoryTheory.Functor.map_id] at u
  exact u

/-- An initial cocone on the entire idempotent shape splits its
idempotent. The reverse leg comes from an actual cocone morphism.
The other edge in the round trip is the join extension above. -/
theorem full_model {D : shape.{u} ⟶ S} {q : ConeData D 0} (h : IsColimitVertex D q) :
    Model (D.app _ (extra star)) (leg star q) := by
  obtain ⟨a,i,j⟩ := Square.initial_edge h (baseCone D)
  refine ⟨_,_,namedLeg star (baseCone D),namedLeg star q,base_value D,rfl,
    Ho.gen (topEdge i j), (leg_comp star i j).symm,?_⟩
  exact top_round h i j (reach_start q) (reach_end q)

variable {L : SSet.{u+1}} {D : L ⟶ ambient k}
  {x y : ConeData D 0} {t : ConeData D 1}

theorem criterion (hx : IsColimitVertex D x)
    (i : (under D).δ 1 t = x) (j : (under D).δ 0 t = y) :
    IsColimitVertex D y ↔ IsIso (Cylinder.classOf (ambient k) t.tip) := by
  subst x y
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  refine ⟨fun hy => Square.iso_map (target D) t (Square.between_initial _ hx hy),fun h => ?_⟩
  exact Cylinder.push_initial (target D) (Assembly.target_lifts D) t
    (ConeRotation.nerve_witness k _ h) hx

theorem universal_of_model (v : L _⦋0⦌) {e : (ambient k) _⦋1⦌}
    (hx : IsColimitVertex D x) (l : Model e (leg v x)) (r : Model e (leg v y)) :
    IsColimitVertex D y := by
  obtain ⟨a,i,j⟩ := Square.initial_edge hx y
  exact (criterion hx i j).mpr (top_iso v i j l r)

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
