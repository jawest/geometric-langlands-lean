import GLCChainRectStrict
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

namespace Slot
variable {P : Finset ℕ} (d : Slot A P p j q w) {F : Family (LinearPost.nerve k)}
  (f : FaceOn F A) {E : Family (ordinary k)} (u : FaceOn E P)
  (e : (E.map (realize k)).Extends F)

abbrev input (f : FaceOn F A) := F.val d.before.y ((f _).mpr d.before_sub)
abbrev pair (f : FaceOn F A) : (ordinary k) _⦋2⦌ := strictCone (short12 (d.input f)) (first (d.input f))

theorem pair_shape : FaceOn (d.after.diagram (d.pair f)) {p,j,w} := by
  intro U
  change U ⊆ d.after.support ↔ _
  rw [d.after_nodes]

include e u in
theorem rim_value :
    strict (E.val d.rim.y ((u _).mpr d.rim_sub)) =
      (LinearPost.nerve k).δ 1 (d.input f) := by
  have h := F.nat (SimplexCategory.δ (1 : Fin 3)).op d.before.y ((f _).mpr d.before_sub)
  exact ((e.2 d.rim.y ((u _).mpr d.rim_sub) (F.down ((f _).mpr d.before_sub)
    (monotone_nodes _ (SimplexCategory.δ (1 : Fin 3)).op))).symm.trans h)

include e u in
theorem compatible : E.Agree (d.after.diagram (d.pair f)) := by
  let B := d.after.diagram (d.pair f)
  have l : E.dom d.rim.support := (u _).mpr d.rim_sub
  have r : B.dom d.rim.support := d.rim_after
  have a : E.val d.rim.y l = B.val d.rim.y r := by
    apply faithful_edge (k:=k)
    have z : B.val d.rim.y r = (ordinary k).δ 1 (d.pair f) :=
      (B.val_eq r (monotone_nodes _ (SimplexCategory.δ (1 : Fin 3)).op) d.rim_eq).trans
        (d.after.drop_val 1 _)
    rw [z]
    refine (d.rim_value f u e).trans ((long_eq (d.input f)).symm.trans ?_)
    exact (congrFun ((realize k).naturality (SimplexCategory.δ (1 : Fin 3)).op) (d.pair f)).symm
  intro t x v b
  apply d.rim.common l r a x
  intro i hi
  have h := (d.pair_shape f _).mp b hi
  have hiP := (u _).mp v hi
  rw [d.rim_nodes]
  simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
  exact h.imp_right (fun k => k.resolve_left (fun y => d.fresh (y ▸ d.old hiP)))

/-- Use the ordinary nerve for the strict extension. Its horn filler
gives all composites, with the prescribed earlier strict face. -/
theorem prolong (old : StrictOn F P) :
    ∃ G : Family (ordinary k), FaceOn G (insert j P) ∧
      F.Agree (G.map (realize k)) ∧
      (∃ a, G.val d.after.y a = d.pair f) := by
  obtain ⟨B,b,l⟩ := old
  obtain ⟨H,h₁,h₂,h⟩ := prefix_fill d b (d.pair_shape f) (d.compatible f b l)
  refine ⟨H.trim _ h,fun _ => Iff.rfl,?_,?_⟩
  · intro t x a v
    have m := (b _).mpr (d.prior x ((f _).mp a) v)
    exact (l.2 x m a).trans (congrArg (fun y => (realize k).app _ y)
      (h₁.2 x m (H.down h v)).symm)
  exact ⟨d.after_sub,(h₂.2 d.after.y (Finset.Subset.refl _) (H.down h d.after_sub)).trans (d.after.recover _)⟩

end Slot

end GLCFoundations.ChainRect
