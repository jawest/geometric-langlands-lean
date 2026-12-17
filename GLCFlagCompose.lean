import GLCFlagFill
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}
open Transport (crush crushR short)
variable (D : Finset J ⥤ Kan.{u}) (d : Word J p) (a : nerve.{u} _⦋n⦌) (W : Grid D a)
theorem base_base {i'' : V.{u} p} (a : (paths (L n i) (L n i')).obj t)
    (b : (paths (L n i') (L n i'')).obj t) :
    baseValue D d (Right.join a b) = (sHomComp (atD D d i) (atD D d i') (atD D d i'')).app t
      (baseValue D d a,baseValue D d b) := by
  unfold baseValue
  rw [Subsingleton.elim (baseArrow d (Right.join a b)) (baseArrow d a ≫ baseArrow d b),
    CategoryTheory.Functor.map_comp,strictComp]

theorem tail_join {j'' : V.{u} n} (b : (paths (R p j) (R p j')).obj t)
    (w : (paths (R p j') (R p j'')).obj t) :
    tailVal a (Right.join b w) = (sHomComp (obj a j) (obj a j') (obj a j'')).app t
      (tailVal a b,tailVal a w) := by
  unfold tailVal short
  erw [push_join _ _ (crushR j')]
  exact congrFun (NatTrans.congr_app (a.map_comp _ _ _) t) (short b,short w)

theorem suffix (b : (cross i j).obj t) (w : (paths (R p j) (R p j')).obj t) :
    attach D d a W (Right.join b w) = (sHomComp (atD D d i) (obj a j) (obj a j')).app t
      (attach D d a W b,tailVal a w) := by
  obtain ⟨x,h⟩ := Sweep.lift_path (x := j) (y := j') (act (back p n)) (fun _ _ => R_le.mp)
    w (fun z h _ => (split z).resolve_left (by rintro ⟨w,rfl⟩; exact not_le_of_gt (sep _ _) h))
  change hi p x = w at h
  have e : short (hi p x) = x := by
    apply flags_ext
    intro r
    rw [short,push_set]
    change act (Transport.crush p n) '' (act (back p n) '' _) = _
    rw [Set.image_image]
    exact (Set.image_congr (fun x _ => crushR (p := p) x)).trans (Set.image_id _)
  subst w
  erw [← splice_sides b,splice_post,attach_splice,attach_splice,tailVal,e]
  exact W.suffix d _ _ x

theorem attach_prefix (b : (paths (L n i') (L n i)).obj t) (w : (cross i j).obj t) :
    attach D d a W (Right.join b w) = (sHomComp (atD D d i') (atD D d i) (obj a j)).app t
      (baseValue D d b,attach D d a W w) := by
  obtain ⟨x,h⟩ := Sweep.lift_path (x := i') (y := i) (act (front p n)) (fun _ _ => L_le.mp)
    b (fun z _ h => (split z).resolve_right (by rintro ⟨w,rfl⟩; exact not_le_of_gt (sep _ _) h))
  change lo n x = b at h
  subst b
  rw [← splice_sides w,splice_pre,attach_splice,attach_splice,Tracks.prepend]
  rw [← Bridge.precomp]
  rfl

end GLCFoundations.Spaces.Subsets
