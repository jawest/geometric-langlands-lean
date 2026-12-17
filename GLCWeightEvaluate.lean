import GLCWeightCuts
/-! # A mixed path supplies a descending flag and a parameter simplex. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q : ℕ}

abbrev StringOf (p : ℕ) := ComposableArrows (Finset (vectors X)) p
abbrev atStage (d : StringOf X p) (i : V.{u} p) := d.obj i.down
abbrev M (s : Finset (vectors X)) := mappingModule k ((stages X).obj s) T
variable (z : (BK.total T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

abbrev cross (i : V.{u} p) (j : V.{u} n) := paths (L n i) (R p j)

def descent (a : (cross i j).obj t) : (BK.flags (atStage X d i)).obj t where
  obj r := Over.mk (d.map (homOfLE (show i.down ≤ (cuts (a.obj r.rev)).1.down from
    (cuts_spec (a.obj r.rev)).2.2.1 _ (a.obj r.rev).left))).op
  map {r s} f := by
    have h := a.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f)))
    have e : (cuts (a.obj s.rev)).1 ≤ (cuts (a.obj r.rev)).1 :=
      (cuts_spec (a.obj r.rev)).2.2.1 _ (h.1.1 (cuts_spec (a.obj s.rev)).1)
    exact Over.homMk (d.map (homOfLE (show (cuts (a.obj s.rev)).1.down ≤ _ from e))).op
      (Subsingleton.elim _ _)
  map_id _ := BK.thin _ _ _
  map_comp _ _ := BK.thin _ _ _

def time (a : (cross i j).obj t) : (Δ[n] : SSet.{u}).obj t :=
  ULift.up (SimplexCategory.Hom.mk ⟨fun r => (cuts (a.obj r.rev)).2.down,by
    intro r s h
    have e := a.map (homOfLE (Fin.rev_le_rev.mpr h))
    exact (cuts_spec (a.obj r.rev)).2.2.2 _ (e.1.1 (cuts_spec (a.obj s.rev)).2.1)⟩)

def readEnd (a : (cross i j).obj t) : (M T X (atStage X d i)).obj t :=
  ((undo (M T X (atStage X d i))).app t).hom
    ((z.app (op (atStage X d i))).app t (descent X d a,time a))

theorem flag_ext {s : Finset (vectors X)} {a b : (BK.flags s).obj t}
    (e : ∀ r, (a.obj r).left.unop = (b.obj r).left.unop) : a = b := by
  refine ComposableArrows.ext (fun r => ?_) (fun _ _ => BK.thin s _ _)
  have h : ∀ x y : Over (op s), x.left.unop = y.left.unop → x = y := by
    rintro ⟨x,⟨⟩,f⟩ ⟨y,⟨⟩,g⟩ h
    have u : x = y := congrArg op h
    subst y
    rw [Subsingleton.elim f g]
  exact h _ _ (e r)

theorem readEnd_map (a : (cross i j).obj t) (θ : t ⟶ s) :
    readEnd T X z d ((cross i j).map θ a) =
      ((M T X (atStage X d i)).map θ).hom (readEnd T X z d a) := by
  let φ := (Span.turn (arr θ.unop)).op
  have e (r : Fin (s.unop.len+1)) :
      θ.unop.toOrderHom r.rev = (φ.unop.toOrderHom r).rev := (Fin.rev_rev _).symm
  have h : descent X d ((cross i j).map θ a) = (BK.flags (atStage X d i)).map φ (descent X d a) := by
    apply flag_ext X
    intro r
    change atStage X d (cuts (a.obj (θ.unop.toOrderHom r.rev))).1 =
      atStage X d (cuts (a.obj (φ.unop.toOrderHom r).rev)).1
    rw [e]
  have g : time ((cross i j).map θ a) = Δ[n].map φ (time a) := by
    apply ULift.ext
    change (_ : s.unop ⟶ ⦋n⦌) = _
    ext r : 3
    change (cuts (a.obj (θ.unop.toOrderHom r.rev))).2.down =
      (cuts (a.obj (φ.unop.toOrderHom r).rev)).2.down
    rw [e]
  let u := z.app (op (atStage X d i))
  let v := M T X (atStage X d i)
  have l := FunctorToTypes.naturality _ _ u φ (descent X d a,time a)
  unfold readEnd
  rw [h,g]
  have w := FunctorToTypes.naturality _ _ (underlyingMap (undo v)) φ (u.app t (descent X d a,time a))
  change _ = (underlying v).map (Span.turn (Span.turn (arr θ.unop))).op _ at w
  rw [Span.turn_turn] at w
  exact (congrArg ((undo v).app s).hom l).trans w

theorem readEnd_tail (a : (cross i j).obj t) (b : (paths (R p j) (R p j')).obj t) :
    readEnd T X z d (Right.join a b) = readEnd T X z d a := by
  have h : descent X d (Right.join a b) = descent X d a := by
    apply flag_ext X
    intro r
    change atStage X d (cuts (a.obj r.rev ≫ b.obj r.rev)).1 = _
    rw [cuts_right]; rfl
  have g : time (Right.join a b) = time a := by
    apply ULift.ext
    change (_ : t.unop ⟶ ⦋n⦌) = _
    ext r : 3
    change (cuts (a.obj r.rev ≫ b.obj r.rev)).2.down = _
    rw [cuts_right]; rfl
  unfold readEnd
  rw [h,g]

theorem readEnd_base (b : (paths (L n i') (L n i)).obj t) (a : (cross i j).obj t)
    (f : atStage X d i' ⟶ atStage X d i) :
    readEnd T X z d (Right.join b a) =
      ((BK.spaces T X).map f.op).app t (readEnd T X z d a) := by
  have h : descent X d (Right.join b a) =
      ((BK.weight _).map f.op).app t (descent X d a) := by
    apply flag_ext X
    intro r
    change atStage X d (cuts (b.obj r.rev ≫ a.obj r.rev)).1 = _
    rw [cuts_left]; rfl
  have g : time (Right.join b a) = time a := by
    apply ULift.ext
    change (_ : t.unop ⟶ ⦋n⦌) = _
    ext r : 3
    change (cuts (b.obj r.rev ≫ a.obj r.rev)).2.down = _
    rw [cuts_left]; rfl
  unfold readEnd
  rw [h,g]
  have l := congrFun (NatTrans.congr_app (z.naturality f.op) t) (descent X d a,time a)
  have e := undo_map (M T X (atStage X d i)) ((Outgoing.tower T X).map f.op)
  exact (congrArg ((undo (M T X (atStage X d i'))).app t).hom l).trans
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app e t))
      ((z.app (op (atStage X d i))).app t (descent X d a,time a)))

end GLCFoundations.FieldStages.Weights
