import GLCBridgeGrid
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
variable {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}

abbrev Data (f : ∀ j, F j ⟶ F (j+1)) (n : ℕ) := ConeData (sequence f) n
abbrev view (b : Data f n) := (unpack b).grid
abbrev apex (b : Data f 0) := atPt b.tip (first 0)
abbrev zero (n : ℕ) := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
abbrev frontPt (n : ℕ) := SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0
abbrev drop (n : ℕ) := SimplexCategory.δ (0 : Fin (n+2))
abbrev peak (X : Kan.{u}) (n : ℕ) := nerve.{u}.map (zero n).op (point X)

theorem peak_unit (X : Kan.{u}) (b : (paths (bump i) (bump j)).obj t) :
    (onTail (peak X n) i j).app t b = unit X t := by
  obtain ⟨c,rfl⟩ := FieldStages.Weights.Sums.tail_surj b
  have h : (onTail (peak X n) i j).app t (upPath c) =
      ((peak X n).map _ _).app t c :=
    same_val (x := i) (y := j) (tail_pad (a := peak X n)) (bumped (peak X n) i) (bumped (peak X n) j) rfl rfl c
  exact h

theorem view_pull (b : Data f n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (l) (i : V.{u} m)
    (p : (link i).obj t) (r : I.obj t) :
    ((view (b.pull θ)).run l i).app t (p,r) =
      ((view b).run l (act θ i)).app t (Cell.pushed θ p,r) := by
  unfold view
  rw [unpack_pull]
  change (((unpack b).car l).film.run (act θ i)).app t
    (Cell.pushed (Span.shift θ) (ins p r)) = _
  rw [ins_push]
  rfl

theorem data_ext {b d : Data f n} (e : b.tip = d.tip) (h : ∀ l (i : V.{u} n) t
    (p : (link i).obj t) (r : I.obj t),
    Right.move rfl (congrArg (fun a => atPt a i) e) (((view b).run l i).app t (p,r)) =
      ((view d).run l i).app t (p,r)) : b = d := by
  have aux {a a' : nerve.{u} _⦋n⦌} (x : Train f a) (y : Train f a') (e : a = a')
      (h : ∀ l (i : V.{u} n) t (p : (link i).obj t) (r : I.obj t),
        Right.move rfl (congrArg (fun a => atPt a i) e) ((x.grid.run l i).app t (p,r)) =
        (y.grid.run l i).app t (p,r)) : knit x = knit y := by
    subst a'
    apply congrArg knit
    apply grid_injective
    apply Grid.ext
    funext l i
    apply NatTrans.ext
    funext t z
    exact h l i t z.1 z.2
  exact (knit_unpack b).symm.trans ((aux _ _ e h).trans (knit_unpack d))

theorem view_eq {b d : Data f n} (e : b = d) {l} {p : (link i).obj t} {r : I.obj t}
    (h : atPt b.tip i = atPt d.tip i) :
    Right.move rfl h (((view b).run l i).app t (p,r)) = ((view d).run l i).app t (p,r) := by
  subst d
  rfl

theorem single (b : (link (first.{u} 0)).obj t) : b = direct t := by
  apply link_ext
  intro l x
  have h : x = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst x
  exact iff_of_true (b.obj l).right ((direct t).obj l).right

abbrev track (b : Data f 0) (l : ℕ) : I ⟶ sHom (F l) (apex b) where
  app t r := ((view b).run l (first 0)).app t (direct t,r)
  naturality _ _ φ := by
    funext r
    refine Eq.trans ?_ (congrFun (((view b).run l (first 0)).naturality φ) (direct _,r))
    exact congrArg (fun p => ((view b).run l (first 0)).app _ (p,I.map φ r))
      (single _).symm

end GLCFoundations.Spaces.Bridge
