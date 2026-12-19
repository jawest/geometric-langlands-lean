import GLCWideLeg
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Wide
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open Windows (Bounds part increasing flat)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {X Y A B T : Ch k}
  {i j l : J} {K : SSet.{u+1}} {g : shape J ⟶ ambient k}

variable {d : K ⟶ ambient k}

/-- Postcomposition of a coherent cocone by a single map reads the
composite on each vertex, up to a homotopy supplied by the lift. -/
theorem post (x : ConeData d 0) (f : tip x ⟶ T) :
    ∃ a : ConeData d 1, (under d).δ 1 a = x ∧ a.tip = edge f := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact Assembly.lift_edge (Assembly.target_lifts d) x (edge f)
    (simplicialNerveVertices.injective rfl)

theorem readPost (v : K _⦋0⦌) {x y : ConeData d 0} {a : ConeData d 1}
    {f : tip x ⟶ T} (s : (under d).δ 1 a = x) (t : (under d).δ 0 a = y)
    (p : a.tip = edge f) :
    ∃ u : objAt d v ⟶ T, y.cells.app _ v = edge u ∧
      gen u = gen ((leg_exists x v).choose ≫ f) := by
  have ht : y.tip = Right.point T :=
    (congrArg ConeData.tip t.symm).trans
      ((congrArg ((ambient k).δ 0) p).trans (simplicialNerveVertices.injective rfl))
  obtain ⟨u,e⟩ := chain_of_edge (X := objAt d v) (Y := T) (y.cells.app _ v)
    ((namedLeg v y).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((namedLeg v y).tgt_eq.trans ht)
  obtain ⟨l,r,w⟩ := sides v s t
  refine ⟨u,e,?_⟩
  rw [gen_comp]
  exact gen_triangle _ _ _ (a.cells.app _ v)
    ⟨l.trans (leg_exists x v).choose_spec,r.trans p,w.trans e⟩

variable [IsFiltered J] {x : ConeData g 0}

/-- No strict functor or cardinality bound on the set of arrows. -/
theorem detect (hx : IsColimitVertex g x) (ht : flat T) {f b : tip x ⟶ T}
    (h : ∀ j, gen (inc x j ≫ f) = gen (inc x j ≫ b)) : gen f = gen b := by
  obtain ⟨a,ha,pa⟩ := post x f
  obtain ⟨c,hc,pc⟩ := post x b
  have localEdge (i : Bounds J) :
      ∃ w : ConeData ((part i).ι ≫ g) 1,
        (under _).δ 1 w = (restrict (part i).ι rfl).app _ ((under g).δ 0 a) ∧
        (under _).δ 0 w = (restrict (part i).ι rfl).app _ ((under g).δ 0 c) ∧
        w.tip = edge (𝟙 T) := by
    let p := (window_cap i.1 i.2).some
    let j := p.top.down.obj 0
    have e : p.top = vertex j := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    obtain ⟨u,l,hu⟩ := readPost (vertex j) ha rfl pa
    obtain ⟨v,r,hv⟩ := readPost (vertex j) hc rfl pc
    erw [← p.reach_end ((under g).δ 0 a),← p.reach_end ((under g).δ 0 c)]
    apply Windows.cross _ _ ((p.reach_start _).trans (p.reach_start _).symm)
      _ _ (hu.trans ((h j).trans hv.symm))
    · exact (congrArg (((under g).δ 0 a).cells.app _) e).trans l
    exact (congrArg (((under g).δ 0 c).cells.app _) e).trans r
  choose w l r v using localEdge
  let data : Windows.Local part ((under g).δ 0 a) ((under g).δ 0 c) T :=
    ⟨Windows.exhaust,w,v,l,r⟩
  obtain ⟨z,u,q,t⟩ := data.global_edge increasing ht
  have base : Assembly.Anchored ((under g).δ 1 a) := ha.symm ▸ Assembly.anchored_of_initial hx
  obtain ⟨y,i,j,p⟩ := Assembly.Frame.triangle (B := under g) a c z base
    (hc.trans ha.symm) q.symm u.symm
  have eq := gen_triangle f (𝟙 T) b y.tip
    ⟨(congrArg ConeData.tip i).trans pa,(congrArg ConeData.tip p).trans t,
      (congrArg ConeData.tip j).trans pc⟩
  rw [← gen_comp,comp_id] at eq
  exact eq.symm

end GLCFoundations.FilteredField.Wide
