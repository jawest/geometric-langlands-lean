import GLCDirectRead
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
variable {J : Type u} {D : Finset J ⥤ C} {X Y Z : C}
variable {a : (SimplicialNerve C) _⦋n⦌} {b : (SimplicialNerve C) _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}
theorem push_read {A T : C} {r s : ℕ} (θ : ⦋r⦌ ⟶ ⦋s⦌)
    {a : (SimplicialNerve C) _⦋r⦌} {b : (SimplicialNerve C) _⦋s⦌}
    (h : a = (SimplicialNerve C).map θ.op b)
    {x y : V.{u} r} {x' y' : V.{u} s} (hx : act θ x = x') (hy : act θ y = y')
    (l : a.obj (pt x) = A) (r : a.obj (pt y) = T)
    (l' : b.obj (pt x') = A) (r' : b.obj (pt y') = T)
    (w : (paths x y).obj t) :
    Right.move l r ((a.map (pt x) (pt y)).app t w) =
    Right.move l' r' ((b.map (pt x') (pt y')).app t
      ((Right.push (act θ) hx hy).app t w)) := by
  subst a x' y'
  rfl


theorem read_natural (c : Data D n) (d : Word J p) (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌)
    {x : V.{u} q} {y : V.{u} m} (u : (Right.leg x).obj t) (v : (link y).obj t) :
    (read (c.pull g) (res d f) x y).app t (u,v) =
      (read c d (act f x) (act g y)).app t (send f u,Spaces.Bridge.Cell.pushed g v) := by
  have h : raw (c.pull g) (res d f) = (SimplicialNerve C).map (both f g).op (raw c d) := by
    have e := congrFun (c.cells.naturality f.op) (ULift.up d)
    change raw c (res d f) = (SimplicialNerve C).map (both f (𝟙 ⦋n⦌)).op (raw c d) at e
    change (SimplicialNerve C).map (both (𝟙 ⦋q⦌) g).op (raw c (res d f)) = _
    erw [e,← FunctorToTypes.map_comp_apply,← op_comp,both_comp,Category.id_comp,Category.comp_id]
  rw [read_apply,read_apply,← splice_map]
  exact push_read (both f g) h (moveL f g x) (moveR f g y) _ _ _ _ (splice u v)

theorem send_id (u : (Right.leg i).obj t) : send (𝟙 ⦋p⦌) u = u := by
  apply flags_ext
  intro r
  rw [send,push_set,extend_id]
  exact Set.image_id _

theorem pushed_id (v : (link j).obj t) : Spaces.Bridge.Cell.pushed (𝟙 ⦋n⦌) v = v := by
  apply flags_ext
  intro r
  ext z
  obtain rfl | ⟨x,rfl⟩ := Span.split z
  · exact iff_of_true ((Spaces.Bridge.Cell.pushed (𝟙 ⦋n⦌) v).obj r).left (v.obj r).left
  rw [Spaces.Bridge.push_mem]
  exact ⟨fun ⟨_,h,e⟩ => (show _ = x from e) ▸ h,fun h => ⟨_,h,rfl⟩⟩

def view (c : Data D n) : Grid D c.tip where
  atVertex j := {
    run := fun d i => read c d i j
    prepend := fun {_} d {_ _ _} x u v => read_pre c d x u v
    pull := by
      intro p q d f i t u v
      have e := congrFun (c.cells.naturality f.op) (ULift.up d)
      change raw c (res d f) = (SimplicialNerve C).map (both f (𝟙 ⦋n⦌)).op (raw c d) at e
      rw [read_apply, read_apply]
      have h := push_read (both f (𝟙 ⦋n⦌)) e (moveL f _ i) (moveR f _ j)
        (src c _ i) (dst c _ j) (src c d (act f i)) (dst c d j) (splice u v)
      have e' := splice_map f (𝟙 ⦋n⦌) u v
      rw [pushed_id] at e'
      exact h.trans (congrArg (fun b => Right.move (src c d (act f i)) (dst c d j)
        (((raw c d).map _ _).app t b)) e') }
  suffix := fun {_} d {_ _ _ _} u v x => read_post c d u v x
end GLCFoundations.FieldStages.Weights.Direct
