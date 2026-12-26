import GLCAmitsurLoopPath

/-! Fundamental group at the zero vertex. Multiplication in Aut reverses
categorical composition, which does not affect the additive answer. -/
open CategoryTheory Simplicial Opposite
open scoped ReflQuiver
open SimplexCategory.Truncated SimplicialObject.Truncated SSet.Truncated
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace GLCAmitsurLoop
variable {k : Type u} [CommRing k] (X : SimplicialObject (ModuleCat.{u} k))

variable {x y z : Vert X}

/-- Explicit composition of edges, subtracting the repeated middle vertex. -/
def combine (a : x ⟶ y) (b : y ⟶ z) : x ⟶ z :=
  ⟨(show X _⦋1⦌ from a.edge) + ((show X _⦋1⦌ from b.edge) - s X y), by
    change d X 1 ((show X _⦋1⦌ from a.edge) + ((show X _⦋1⦌ from b.edge) - s X y)) = _
    rw [map_add, map_sub, ds1, show d X 1 b.edge = y from b.src_eq, sub_self, add_zero]
    exact a.src_eq, by
    change d X 0 ((show X _⦋1⦌ from a.edge) + ((show X _⦋1⦌ from b.edge) - s X y)) = _
    rw [map_add, map_sub, ds0, show d X 0 a.edge = y from a.tgt_eq, add_comm, sub_add_cancel]
    exact b.tgt_eq⟩

theorem gen_combine (a : x ⟶ y) (b : y ⟶ z) :
    gen X (combine X a b) = gen X a ≫ gen X b := by
  refine gen_triangle X a b _ (S X 1 a.edge + S X 0 ((show X _⦋1⦌ from b.edge) - s X y)) ?_ ?_ ?_
  · change D X 2 _ = _
    rw [map_add, ds21, ds20, map_sub, ds1, show d X 1 b.edge = y from b.src_eq,
      sub_self, map_zero, add_zero]
  · change D X 0 _ = _
    rw [map_add, ds01, ds00, show d X 0 a.edge = y from a.tgt_eq, add_comm, sub_add_cancel]
  · change D X 1 _ = _
    rw [map_add, ds11, ds10]; rfl

private theorem shorten (p : Quiver.Path x y) :
    ∃ b : x ⟶ y, gen X b = (paths X).map p := by
  induction p with
  | nil => exact ⟨𝟙rq x, gen_id X x⟩
  | @cons y z p q ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨combine X b q, ?_⟩
    change gen X (combine X b q) = (paths X).map (p ≫ q.toPath)
    rw [Functor.map_comp, gen_combine, hb]
    rfl

/-- A reverse edge before passing to the homotopy category. -/
def reverse (a : x ⟶ y) : y ⟶ x :=
  ⟨s X x + s X y - (show X _⦋1⦌ from a.edge), by
    change d X 1 (s X x + s X y - (show X _⦋1⦌ from a.edge)) = _
    rw [map_sub, map_add, ds1, ds1, show d X 1 a.edge = x from a.src_eq,
      add_comm, add_sub_cancel_right], by
    change d X 0 (s X x + s X y - (show X _⦋1⦌ from a.edge)) = _
    rw [map_sub, map_add, ds0, ds0, show d X 0 a.edge = y from a.tgt_eq,
      add_sub_cancel_right]⟩

theorem gen_iso (a : x ⟶ y) : IsIso (gen X a) := by
  let e : X _⦋1⦌ := a.edge
  have l : combine X a (reverse X a) = 𝟙rq x := by
    apply SSet.OneTruncation₂.Hom.ext
    change e + (s X x + s X y - e - s X y) = s X x
    abel
  have r : combine X (reverse X a) a = 𝟙rq y := by
    apply SSet.OneTruncation₂.Hom.ext
    change s X x + s X y - e + (e - s X x) = s X y
    abel
  exact ⟨gen X (reverse X a), by rw [← gen_combine, l, gen_id],
    by rw [← gen_combine, r, gen_id]⟩

/-- Thus the actual path quotient used below is a groupoid. -/
theorem all_iso {u v : SSet.hoFunctor.obj (space X)} (f : u ⟶ v) : IsIso f := by
  obtain ⟨⟨x⟩⟩ := u
  obtain ⟨⟨y⟩⟩ := v
  obtain ⟨⟨p⟩⟩ := f
  obtain ⟨a,h⟩ := shorten X (x := x) (y := y) p
  change IsIso ((paths X).map p)
  rw [← h]
  exact gen_iso X a

def arrow (v : basedEdges X) : origin X ⟶ origin X :=
  ⟨v.val, v.property.2, v.property.1⟩

def loop (v : basedEdges X) : base X ⟶ base X := gen X (arrow X v)

theorem loop_zero : loop X 0 = 𝟙 _ := by
  have h : arrow X 0 = 𝟙rq (origin X) := by
    apply SSet.OneTruncation₂.Hom.ext
    exact (map_zero (s X)).symm
  rw [loop, h, gen_id]

theorem loop_add (v w : basedEdges X) : loop X (v+w) = loop X v ≫ loop X w := by
  have h : arrow X (v+w) = combine X (arrow X v) (arrow X w) := by
    apply SSet.OneTruncation₂.Hom.ext
    change v.val + w.val = v.val + (w.val - s X 0)
    rw [map_zero, sub_zero]
  rw [loop, h, gen_combine]; rfl

theorem loop_eq (v w : basedEdges X) : loop X v = loop X w ↔ edgeClass X v = edgeClass X w := by
  refine ⟨fun h => normalized_boundary X v w (detect X (arrow X v) (arrow X w) h), ?_⟩
  intro h
  obtain ⟨t,ht,hu,hv⟩ := (edgeClass_eq_iff_triangle X v w).mp h
  have e : loop X w = loop X 0 ≫ loop X v :=
    gen_triangle X (arrow X 0) (arrow X v) (arrow X w) t hv ht hu
  rw [loop_zero, Category.id_comp] at e
  exact e.symm

def turn (v : basedEdges X) : piOne X where
  hom := loop X v
  inv := loop X (-v)
  hom_inv_id := by rw [← loop_add, add_neg_cancel, loop_zero]
  inv_hom_id := by rw [← loop_add, neg_add_cancel, loop_zero]

theorem turn_add (v w : basedEdges X) : turn X (v+w) = turn X v * turn X w := by
  apply CategoryTheory.Aut.ext
  change loop X _ = loop X w ≫ loop X v
  rw [add_comm, loop_add]

theorem turn_eq (v w : basedEdges X) : turn X v = turn X w ↔ edgeClass X v = edgeClass X w :=
  ⟨fun h => (loop_eq X v w).mp (congrArg Iso.hom h),
    fun h => CategoryTheory.Aut.ext ((loop_eq X v w).mpr h)⟩

theorem turn_surjective : Function.Surjective (turn X) := by
  intro p
  have rep (a : base X ⟶ base X) : ∃ v, loop X v = a := by
    obtain ⟨⟨q⟩⟩ := a
    obtain ⟨b,hb⟩ := shorten X (x := origin X) (y := origin X) q
    exact ⟨⟨b.edge, b.tgt_eq, b.src_eq⟩, hb⟩
  obtain ⟨v,hv⟩ := rep p.hom
  exact ⟨v, CategoryTheory.Aut.ext hv⟩

def piHomology : piOne X ≃* Multiplicative ((Abelian.DoldKan.N.obj X).homology 1) where
  toFun p := Multiplicative.ofAdd (edgeClass X ((turn_surjective X p).choose))
  invFun a := turn X ((edgeClass_surjective X a.toAdd).choose)
  left_inv p := by
    refine Eq.trans ?_ (turn_surjective X p).choose_spec
    apply (turn_eq X _ _).mpr
    exact (edgeClass_surjective X _).choose_spec
  right_inv a := by
    apply Multiplicative.toAdd.injective
    refine Eq.trans ?_ (edgeClass_surjective X a.toAdd).choose_spec
    apply (turn_eq X _ _).mp
    exact (turn_surjective X _).choose_spec
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    change edgeClass X _ = edgeClass X _ + edgeClass X _
    rw [← map_add, ← turn_eq, turn_add, (turn_surjective X p).choose_spec,
      (turn_surjective X q).choose_spec, (turn_surjective X (p*q)).choose_spec]

theorem piHomology_turn (v : basedEdges X) :
    (piHomology X (turn X v)).toAdd = edgeClass X v :=
  (turn_eq X _ v).mp (turn_surjective X (turn X v)).choose_spec

end GLCAmitsurLoop
