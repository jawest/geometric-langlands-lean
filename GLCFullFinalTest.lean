import GLCFullFinal

/-! Signed coherent triangles on the common full final row. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
namespace GLCFoundations.FullFinal.Test
open CoherentNerve Cocones Assembly PathExtension EndpointPath FiniteSubcomplex
open Poset (shape vertex interval)
open Envelope (index)
open FieldStages.Weights
open scoped Classical FieldStages.Weights
open Square.Rational (N side coefficient coefficient_eq actualPath C)
open FiberCone.Cospan (line)
open FiniteSupport.Rational (copies)
attribute [local instance high] Preorder.smallCategory

abbrev Stage := Finset (Set ℕ)
abbrev Index := Fin 4 × Stage
abbrev D := FiniteSupport.strictDiagram copies
abbrev topRow : Stage →o Index := ⟨fun s => (3,s),fun _ _ h => ⟨le_rfl,h⟩⟩
abbrev stage : Index →o Stage := ⟨Prod.snd,fun _ _ h => h.2⟩
abbrev triangle (r : ℚ) : (Δ[2] : SSet.{1}) ⟶ N := SSet.yonedaEquiv.symm (side r)

variable {Q : Type} [PartialOrder Q] [OrderBot Q]
private def grow {n : ℕ} (x : ComposableArrows Q n) (i : I.{1} _⦋n⦌) : ComposableArrows Q n where
  obj j := if i.down.toOrderHom j = 0 then ⊥ else x.obj j
  map {j l} f := homOfLE (by
    have a := i.down.toOrderHom.monotone (leOfHom f)
    split
    · exact bot_le
    next h =>
      rw [if_neg (fun t => h (le_antisymm (a.trans t.le) (Fin.zero_le _)))]
      exact leOfHom (x.map f))

private def growth (Q : Type) [PartialOrder Q] [OrderBot Q] : shape Q ⊗ I ⟶ shape Q where
  app t z := ULift.up (grow (n := t.unop.len) z.1.down z.2)
  naturality _ _ _ := rfl

/-- Lift the support diagram to cocones under the specified triangle. -/
theorem family (r : ℚ) :
    ∃ b : shape Stage ⟶ under (triangle r), b ≫ target (triangle r) = D := by
  letI : SSet.Quasicategory N := mappingNerve_quasicategory ℚ
  let d := triangle r
  let e := D
  let x := lastCone d
  let a := edge (0 : simplicialNerveVertices x.tip ⟶ simplicialNerveVertices (e.app _ (vertex ⊥)))
  have t : N.δ 0 a = e.app _ (vertex ⊥) := simplicialNerveVertices.injective rfl
  obtain ⟨g,_,f⟩ := lift_edge (target_lifts d) x a (simplicialNerveVertices.injective rfl)
  let y := (under d).δ 0 g
  have q : (target d).app _ y = e.app _ (vertex ⊥) :=
    (congrFun ((target d).naturality (SimplexCategory.δ 0).op) g).trans
      ((congrArg (N.δ 0) f).trans t)
  let A : (shape Stage).Subcomplex := ⊥
  let v := constant (shape Stage) y
  obtain ⟨H,u,_,_⟩ := Cylinder.lift (left_of_before (target_lifts d)) A (growth Stage ≫ e)
    v (hold _ ≫ A.ι ≫ v) (by
      intro r z
      refine (point_map (target d) y r).trans ((congrArg (fun l => Cylinder.point l r) q).trans ?_)
      refine (point_map e (vertex ⊥) r).symm.trans ?_
      exact congrArg (e.app r) (ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl)
        (fun _ _ _ => Subsingleton.elim _ _))))
    (fun _ x _ => (show False from x.property).elim) (fun _ _ => rfl)
  refine ⟨endpoint _ 1 ≫ H,?_⟩
  rw [Category.assoc,u]
  rfl

/-- Levels 0, 1, 2 use the triangle block. Level 3 uses the support block. -/
private def pick {n : ℕ} (w : ComposableArrows Index n) : ⦋n⦌ ⟶ block 2 n :=
  SimplexCategory.Hom.mk ⟨fun i =>
    if h : (w.obj i).1.val < 3 then val (front 2 n) ⟨(w.obj i).1.val,h⟩
    else val (back 2 n) i, by
      intro i j e
      have a : (w.obj i).1 ≤ (w.obj j).1 := (leOfHom (w.map (homOfLE e))).1
      dsimp only
      split <;> split
      · exact (val (front 2 n)).monotone a
      · exact (separated _ _).le
      · exact False.elim (by omega)
      exact (val (back 2 n)).monotone e⟩

variable {r : ℚ} (b : shape Stage ⟶ under (triangle r))

def whole : shape Index ⟶ N where
  app t z := N.map (pick (n := t.unop.len) z.down).op
    (read (b.app t ((Envelope.index stage).app t z)))
  naturality t s θ := by
    funext z
    let f := Right.arr θ.unop
    let y := (shape Index).map θ z
    let x := (Envelope.index stage).app t z
    have h : b.app s ((Envelope.index stage).app s y) = ConeData.pull f (b.app t x) :=
      congrFun (b.naturality θ) x
    have p : pick (n := s.unop.len) y.down ≫ both (𝟙 ⦋2⦌) f =
        f ≫ pick (n := t.unop.len) z.down := by
      ext i : 3
      change val (both (𝟙 ⦋2⦌) f) (val (pick (n := s.unop.len) y.down) i) =
        val (pick (n := t.unop.len) z.down) (val f i)
      change val _ (if h : (z.down.obj (val f i)).1.val < 3 then _ else _) =
        (if h : (z.down.obj (val f i)).1.val < 3 then _ else _)
      split
      · exact both_front _ _ _
      exact both_back _ _ _
    change N.map _ (read (b.app s ((Envelope.index stage).app s y))) =
      N.map f.op (N.map _ (read (b.app t x)))
    rw [h,read_pull,← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
      ← op_comp,← op_comp,p]

theorem upper (h : b ≫ target (triangle r) = D) :
    Envelope.index topRow ≫ whole b = D := by
  apply NatTrans.ext
  funext t z
  let x := (Envelope.index topRow).app t z
  have w : pick (n := t.unop.len) x.down = back 2 t.unop.len := by ext i : 3; rfl
  change N.map (pick (n := t.unop.len) x.down).op (read (b.app t z)) = _
  rw [w,read_tip]
  exact congrFun (NatTrans.congr_app h t) z

def flag (s : Stage) : (shape Index) _⦋2⦌ :=
  ULift.up (ComposableArrows.mk₂
    (homOfLE (show ((0,s) : Index) ≤ (1,s) from ⟨by exact (by decide : (0 : Fin 4) ≤ 1),le_rfl⟩))
    (homOfLE (show ((1,s) : Index) ≤ (2,s) from ⟨by exact (by decide : (1 : Fin 4) ≤ 2),le_rfl⟩)))

theorem lower (s : Stage) : (whole b).app _ (flag s) = side r := by
  have w : pick (n := 2) (flag s).down = front 2 2 := by ext i : 3; fin_cases i <;> rfl
  change N.map (pick (n := 2) (flag s).down).op (read _) = _
  rw [w,read_base,triangle,Equiv.apply_symm_apply]

theorem nonstrict (a : r ≠ 0) (s : Stage) (u : ComposableArrows (Ch ℚ) 2) :
    (whole b).app _ (flag s) ≠ strict u := by
  rw [lower]
  intro e
  have g : ∃ x, trianglePath (C := Ch ℚ) (side r) = (sHom _ _).σ 0 x := by
    rw [e]
    let f := u.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))
    exact ⟨homEquiv' _ _ f,(ConeRotation.constant_degen f).symm⟩
  obtain ⟨x,l⟩ := g
  change actualPath r = ((mappingModule ℚ line C).σ 0).hom x at l
  have z := coefficient_eq r
  unfold coefficient at z
  dsimp only at z
  rw [l,simplexRead_degenerate] at z
  exact a (by simpa using z.symm)

abbrev exampleAt (r : ℚ) := whole (family r).choose

/-- Opposite nonzero tracks are distinguished even though all three
edges agree. Both diagrams have the same prescribed support row. -/
theorem signs (s : Stage) :
    (exampleAt 1).app _ (flag s) ≠ (exampleAt (-1)).app _ (flag s) ∧
    ∀ i : Fin 3, N.δ i ((exampleAt 1).app _ (flag s)) =
      N.δ i ((exampleAt (-1)).app _ (flag s)) := by
  unfold exampleAt
  rw [lower,lower]
  constructor
  · intro q
    have he {x y : N _⦋2⦌} (h : x = y) :
        HEq (trianglePath (C := Ch ℚ) x) (trianglePath (C := Ch ℚ) y) := by subst y; rfl
    have w : actualPath 1 = actualPath (-1) := eq_of_heq (he q)
    have u : coefficient 1 = coefficient (-1) := by unfold coefficient; rw [w]
    rw [coefficient_eq,coefficient_eq] at u
    exact (by decide : (1 : ℚ) ≠ -1) u
  intro i
  have f := Square.Rational.side_faces 1
  have g := Square.Rational.side_faces (-1)
  fin_cases i
  · exact f.2.1.trans g.2.1.symm
  · exact f.2.2.trans g.2.2.symm
  exact f.1.trans g.1.symm

def large : Set Index := {p | 3 ≤ p.2.card}
abbrev row : large →o Index := ⟨Subtype.val,fun _ _ h => h⟩

theorem cofinal (s : Index) : ∃ t ∈ large, s ≤ t := by
  obtain ⟨t,_,h⟩ := (Set.infinite_univ (α := Set ℕ)).exists_subset_card_eq 3
  exact ⟨(s.1,s.2 ⊔ t),h.ge.trans
    (Finset.card_le_card (show t ≤ s.2 ⊔ t from le_sup_right)),le_rfl,le_sup_left⟩

theorem filtered : IsFiltered large where
  nonempty := by
    obtain ⟨t,h,_⟩ := cofinal ⊥
    exact ⟨⟨t,h⟩⟩
  cocone_objs a b := by
    obtain ⟨c,h,t⟩ := cofinal (a.val ⊔ b.val)
    exact ⟨⟨c,h⟩,homOfLE (le_sup_left.trans t),homOfLE (le_sup_right.trans t),trivial⟩
  cocone_maps := fun _ Y _ _ => ⟨Y,𝟙 _,Subsingleton.elim _ _⟩

theorem full : row.monotone.functor.Full where
  map_surjective := fun y => ⟨homOfLE (leOfHom y),Subsingleton.elim _ _⟩

attribute [local instance] filtered full

theorem final : row.monotone.functor.Final := by
  apply (Functor.final_iff_of_isFiltered _).mpr
  refine ⟨?_,fun {_ c} _ _ => ⟨c,𝟙 _,Subsingleton.elim _ _⟩⟩
  intro p
  obtain ⟨q,u,t⟩ := cofinal p
  exact ⟨⟨q,u⟩,⟨homOfLE t⟩⟩

attribute [local instance] final

theorem uncountableCofinality (c : ℕ → large) : ¬ ∀ p, ∃ n, p ≤ c n := by
  intro h
  apply FiniteSupport.no_countable_cofinal (fun n => (c n).val.2)
  intro s
  obtain ⟨q,v,w⟩ := cofinal (topRow s)
  obtain ⟨n,l⟩ := h ⟨q,v⟩
  exact ⟨n,w.2.trans l.2⟩

/-- A retraction would send the empty support to a large subset
contained in every large support. This already fails on edges. -/
theorem noRetraction (r : shape Index ⟶ shape large) (q : index row ≫ r = 𝟙 _) : False := by
  let f := fun s : Index => (r.app _ (vertex s)).down.obj 0
  have m : Monotone f := by
    intro s t h
    let x := interval h
    let w := r.app _ x
    have a (i : Fin 2) :
        f (x.down.obj i) = w.down.obj i := by
      let g := (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
      have l : (shape Index).map g x = vertex (x.down.obj i) :=
        ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _))
      unfold f
      rw [← l]
      exact congrArg (fun z : (shape large) _⦋0⦌ => z.down.obj 0) (congrFun (r.naturality g) x)
    have e : w.down.obj 0 ≤ w.down.obj 1 := leOfHom (w.down.map (homOfLE (by decide)))
    exact (a 0).le.trans (e.trans (a 1).ge)
  have back (s : large) : f s.val = s :=
    congrArg (fun z : (shape large) _⦋0⦌ => z.down.obj 0)
      (congrFun (NatTrans.congr_app q _) (vertex s))
  have a : 3 ≤ (f ⊥).val.2.card := (f ⊥).property
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (f ⊥).val.2.card by omega)
  obtain ⟨t,ht,ht'⟩ := (Set.finite_singleton x).infinite_compl.exists_subset_card_eq 3
  let y : large := ⟨(0,t),ht'.ge⟩
  have b : (f ⊥).val.2 ⊆ t := ((m (show ⊥ ≤ y.val from bot_le)).trans (back y).le).2
  exact ht (b hx) rfl

theorem noClosure : ¬ Nonempty (Envelope.Closure (index row)) :=
  fun ⟨c⟩ => noRetraction c.r c.back

/-- Below the row, the new diagram contracts the three levels to
level zero. No restriction is imposed on the comparison off the row. -/
def flatten : Index →o Index where
  toFun x := if 3 ≤ x.2.card then x else ⊥
  monotone' := by
    intro x y h
    dsimp only
    split
    · rename_i a
      rw [if_pos (a.trans (Finset.card_le_card h.2))]
      exact h
    exact bot_le

abbrev changed (r : ℚ) := index flatten ≫ exampleAt r

theorem agrees (r : ℚ) : index row ≫ changed r = index row ≫ exampleAt r := by
  have m : index row ≫ index flatten = index row := by
    apply NatTrans.ext
    funext t x
    refine ULift.ext _ _ (ComposableArrows.ext ?_ (fun _ _ => Subsingleton.elim _ _))
    intro i
    exact if_pos (x.down.obj i).property
  unfold changed
  rw [← Category.assoc,m]

def shared (s : Stage) (h : 3 ≤ s.card) : (shape large) _⦋2⦌ :=
  let a : large := ⟨(0,s),h⟩
  let b : large := ⟨(1,s),h⟩
  let c : large := ⟨(2,s),h⟩
  ULift.up (ComposableArrows.mk₂
    (homOfLE (show a ≤ b from ⟨by exact (by decide : (0 : Fin 4) ≤ 1),le_rfl⟩))
    (homOfLE (show b ≤ c from ⟨by exact (by decide : (1 : Fin 4) ≤ 2),le_rfl⟩)))

theorem readShared (r : ℚ) (s : Stage) (h : 3 ≤ s.card) :
    (index row ≫ changed r).app _ (shared s h) = (exampleAt r).app _ (flag s) := by
  rw [agrees]
  have e : (index row).app _ (shared s h) = flag s :=
    ULift.ext _ _ (ComposableArrows.ext (by intro i;fin_cases i <;> rfl)
      (fun _ _ => Subsingleton.elim _ _))
  exact congrArg ((exampleAt r).app _) e

/-- These are triangles of the common final restriction itself. -/
theorem signed (s : Stage) (h : 3 ≤ s.card) :
    let v := fun r => (index row ≫ changed r).app _ (shared s h)
    v 1 ≠ v (-1) ∧ (∀ i : Fin 3, N.δ i (v 1) = N.δ i (v (-1))) ∧
    ∀ f : ComposableArrows (Ch ℚ) 2, v 1 ≠ strict f := by
  dsimp only
  rw [readShared,readShared]
  exact ⟨(signs s).1,(signs s).2,nonstrict _ (by decide : (1 : ℚ) ≠ 0) s⟩

theorem differs (r : ℚ) (h : r ≠ 0) :
    (changed r).app _ (flag ∅) ≠ (exampleAt r).app _ (flag ∅) := by
  let p := SimplexCategory.const ⦋2⦌ ⦋0⦌ 0
  let x := vertex (⊥ : Index)
  have a : (index flatten).app _ (flag ∅) = (shape Index).map p.op x := by
    refine ULift.ext _ _ (ComposableArrows.ext ?_ (fun _ _ => Subsingleton.elim _ _))
    intro i
    fin_cases i <;> rfl
  let z := (exampleAt r).app _ x
  let u := ComposableArrows.mk₀ (simplicialNerveVertices z)
  have e : z = strict u := simplicialNerveVertices.injective rfl
  have w : (changed r).app _ (flag ∅) =
      strict ((nerve (Ch ℚ)).map p.op u) := by
    refine (congrArg ((exampleAt r).app _) a).trans ?_
    refine (congrFun ((exampleAt r).naturality p.op) x).trans ?_
    exact (congrArg (N.map p.op) e).trans (FilteredField.strict_map u p)
  exact fun g => nonstrict _ h ∅ _ (g.symm.trans w)

theorem original (r : ℚ) :
    ∃ x : ConeData (exampleAt r) 0, x.tip = (FiniteSupport.cone copies).tip ∧
      IsColimitVertex (exampleAt r) x ∧ ∀ A : Ch ℚ, PerfectNerve.Good A →
        IsColimitVertex (exampleAt r ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  let i := OrderHom.id (α := Stage)
  have v : DirectFinal.FinalSections (index i) := by
    intro E p hp a e
    exact ⟨a,rfl,e⟩
  have w : DirectFinal.FinalSections (index topRow) := by
    intro E p hp a e
    exact DirectFinal.sections topRow (fun {_ _} l => l.2)
      (fun t => ⟨t.2,Fin.le_last _,le_rfl⟩) hp a e
  have q : index topRow ≫ exampleAt r = index i ≫ D := upper _ (family r).choose_spec
  letI : SSet.Quasicategory N := mappingNerve_quasicategory ℚ
  letI := Spaces.quasicategory.{0}
  obtain ⟨m,_,t,g⟩ := FullFinal.compare (d := D) v w q
  let x := FiniteSupport.cone copies
  exact ⟨m.app _ x,congrFun (NatTrans.congr_app t _) x,
    (g x).1.mpr (Direct.colimit copies), fun A a => ((g x).2 _).mpr (Direct.preserved copies A a).2⟩

/-- A single cocone works for all perfect probes, with exactly the
specified (non-strict) common restriction. -/
theorem transfer (r : ℚ) :
    ∃ (x : ConeData (exampleAt r) 0) (y : ConeData (changed r) 0),
      IsColimitVertex (exampleAt r) x ∧ y.tip = (FiniteSupport.cone copies).tip ∧
      (restrict _ (agrees r)).app _ y = (restrict _ rfl).app _ x ∧
      IsColimitVertex (changed r) y ∧ ∀ A : Ch ℚ, PerfectNerve.Good A →
        IsColimitVertex (exampleAt r ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) ∧
        IsColimitVertex (changed r ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) y) := by
  obtain ⟨x,t,h,g⟩ := original r
  obtain ⟨y,w,u,z,v⟩ := FullFinal.perfect row row (agrees r) h g
  exact ⟨x,y,h,w.trans t,u,z,fun A a => ⟨g A a,v A a⟩⟩

end GLCFoundations.FullFinal.Test
