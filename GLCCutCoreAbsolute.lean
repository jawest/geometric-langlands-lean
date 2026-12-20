import GLCApexCutSweep
import GLCChartColimitIndex

/-! Absolute finite-subset cocones in an arbitrary quasicategory.
Lift the reversible diagram to the full subcomplex of initial objects
under its least vertex, then extend it across a new terminal vertex. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.CutCore
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly FilteredField
open CoherentNerve.Span.Under (RightInitial)
open Cylinder (Witness)
open FiniteSubcomplex.Envelope (index witness_map)
open ApexCut (root spoke Reversible tail)
variable {X S T : SSet.{u+1}} {J : Type u} {n : ℕ}

open PerfectNerve (atV full point_map point_nat)
open ChosenFiniteProducts (toUnit)

abbrev core (X : SSet.{u+1}) := full (X:=X) RightInitial

theorem initial (z : (core X : SSet) _⦋0⦌) : RightInitial (X:=X) z.val := by
  have h : RightInitial (X:=X) (ApexNet.start z.val) := z.property 0
  rwa [ApexNet.start_zero] at h

theorem invert (e : (core X : SSet) _⦋1⦌) : Witness X e.val :=
  ChartColimit.between e.val (initial ((core X : SSet).δ 1 e))
    (initial ((core X : SSet).δ 0 e))

/-- All parameter boundaries extend in a nonempty full subcomplex of initial objects. -/
theorem covers (b : (core X : SSet) _⦋0⦌) :
    Covers (toUnit (core X : SSet)) := by
  constructor
  · exact fun _ => ⟨b,Subsingleton.elim (α:=PUnit.{u+2}) _ _⟩
  intro n w _ _
  let v := w.map (core X).ι
  have e (j : Fin (n+1)) : ApexNet.start (v.face j.succ) = ApexNet.start (v.face 1) := by
    cases n with
    | zero => rw [show j = 0 from Subsingleton.elim (α:=Fin 1) _ _];rfl
    | succ n =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        have a := v.compat (Fin.succ 0) j.succ (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
        exact (ApexNet.start_face _ 0).symm.trans ((congrArg ApexNet.start a).trans
          (ApexNet.start_face _ j))
  have h : RightInitial (X:=X) (ApexNet.start (v.face 1)) := (w.face 1).property 0
  obtain ⟨z,r,m⟩ := ApexNet.fill (anchored_of_initial h) v e
  refine ⟨⟨z,?_⟩,fun j => Subtype.ext (m j),Subsingleton.elim (α:=PUnit.{u+2}) _ _⟩
  intro i
  cases i using Fin.cases with
  | zero => change RightInitial (ApexNet.start z);rwa [r]
  | succ j =>
    have l : atV z j.succ = atV (v.face 0) j := by
      rw [← m 0]
      exact (point_map z (SimplexCategory.δ 0) j).symm
    rw [l]
    exact (w.face 0).property j

def prepend (x : (shape (Finset J)) _⦋n⦌) : (shape (Finset J)) _⦋n+1⦌ :=
  ULift.up {
    obj := Fin.cons ∅ x.down.obj
    map {i j} e := homOfLE (by
      cases i using Fin.cases with
      | zero => exact Finset.empty_subset _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos i) (leOfHom e)).elim
        | succ j => exact leOfHom (x.down.map (homOfLE (Fin.succ_le_succ_iff.mp (leOfHom e))))) }

theorem before (x : (shape (Finset J)) _⦋n⦌) :
    (shape (Finset J)).map (front 0 n).op (prepend x) = vertex (root J) :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

theorem after (x : (shape (Finset J)) _⦋n⦌) :
    (shape (Finset J)).map (back 0 n).op (prepend x) = x := by
  apply ULift.ext
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
  change (prepend x).down.obj ((back 0 n).toOrderHom i) = _
  rw [show (back 0 n).toOrderHom i = i.succ from Fin.ext (Nat.add_comm 1 _)]
  rfl

variable (d : shape (Finset J) ⟶ S)
abbrev anchor := ChartColimit.pt (d.app _ (vertex (root J)))

def stage (x : (shape (Finset J)) _⦋n⦌) : ConeData (anchor d) n :=
  pack _ (n:=n) (d.app _ (prepend x)) (by
    rw [anchor,ChartColimit.pt,Equiv.apply_symm_apply,← FunctorToTypes.naturality,before])

theorem stage_read (x : (shape (Finset J)) _⦋n⦌) :
    Cocones.read (stage d x) = d.app _ (prepend x) := read_pack _ _ _

/-- Prepend the root to every ordered simplex, including repetitions. -/
def rise : shape (Finset J) ⟶ under (anchor d) where
  app t x := stage d (n:=t.unop.len) x
  naturality t s θ := by
    funext x
    apply read_inj
    change Cocones.read (stage d (n:=s.unop.len) _) = Cocones.read ((stage d (n:=t.unop.len) x).pull (Right.arr θ.unop))
    rw [read_pull,stage_read,stage_read,both_zero,← FunctorToTypes.naturality]
    apply congrArg (d.app _)
    apply ULift.ext
    exact ComposableArrows.ext (by intro i;cases i using Fin.cases <;> rfl)
      (fun _ _ => Subsingleton.elim _ _)

theorem rise_tip : rise d ≫ target _ = d := by
  apply NatTrans.ext
  funext t x
  change ((rise d).app _ x).tip = d.app _ x
  rw [← read_tip]
  change S.map _ (Cocones.read (stage d (n:=t.unop.len) x)) = _
  rw [stage_read,← FunctorToTypes.naturality,after]
  rfl

def marked [SSet.Quasicategory S] (h : Reversible d) :
    shape (Finset J) ⟶ (core (under (anchor d)) : SSet) where
  app t x := ⟨(rise d).app t x,by
    intro i
    change RightInitial (PerfectNerve.atV (n:=t.unop.len) ((rise d).app _ x) i)
    rw [PerfectNerve.point_nat]
    apply (ChartColimit.point_test _).mpr
    change Witness S (Cocones.read (stage d (n:=0) (PerfectNerve.atV (n:=t.unop.len) x i)))
    rw [stage_read,show prepend (PerfectNerve.atV (n:=t.unop.len) x i) = spoke (x.down.obj i)
      from ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))]
    exact h _⟩
  naturality t s θ := by funext x;exact Subtype.ext (FunctorToTypes.naturality _ _ (rise d) θ x)

open FieldStages.Weights.Telescope.Ordinal (right_lifting)

/-- Use a genuine extension across the inclusion into WithTop. -/
theorem cap (a : shape (Finset J) ⟶ (core X : SSet)) : Nonempty (ConeData a 0) := by
  let j : Finset J →o WithTop (Finset J) := ⟨WithTop.some,fun _ _ l => WithTop.coe_le_coe.mpr l⟩
  haveI : Mono (index j) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro t
    apply (mono_iff_injective _).mpr
    intro x y e
    refine ULift.ext _ _ (ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _))
    exact WithTop.coe_eq_coe.mp (congrArg (fun z : (shape (WithTop (Finset J))).obj t =>
      z.down.obj i) e)
  haveI := right_lifting (covers (X:=X) (a.app _ (vertex (root J)))) (index j)
  have sq : CommSq a (index j) (toUnit _) (toUnit _) := ⟨rfl⟩
  let c := (ChartColimit.cap (C:=WithTop (Finset J)) isTerminalTop).baseCone sq.lift
  exact ⟨(Cocones.restrict (d:=sq.lift) (index j) sq.fac_left).app _ c⟩

theorem project (a : shape (Finset J) ⟶ (core X : SSet)) (q : X ⟶ S)
    {d : shape (Finset J) ⟶ S} (r : a ≫ (core X).ι ≫ q = d) :
    ∃ z : ConeData d 0, ∀ i, Witness S (z.cells.app _ (vertex i)) := by
  subst d
  obtain ⟨y⟩ := cap a
  exact ⟨Spaces.applyCone ((core X).ι ≫ q) y,fun i =>
    witness_map q (invert (X:=X) (y.cells.app _ (vertex i)))⟩

variable [SSet.Quasicategory S] {d : shape (Finset J) ⟶ S}

theorem universal (h : Reversible d) :
    ∃ z : ConeData d 0, IsColimitVertex d z ∧ ∀ i, Witness S (z.cells.app _ (vertex i)) := by
  obtain ⟨z,r⟩ := project (marked d h) (target _) (d:=d) (rise_tip d)
  exact ⟨z,ApexCut.absolute z r (𝟙 _),r⟩

/-- Compare with the diagram in the full subcomplex of initial objects.
Only the chosen cocone and its universal property enter here. -/
theorem root_leg (h : Reversible d) {x : ConeData d 0} (a : IsColimitVertex _ x) :
    Witness S (x.cells.app _ (vertex (root J))) := by
  obtain ⟨z,b,r⟩ := universal h
  obtain ⟨e,l,t⟩ := Square.initial_edge b x
  have w := witness_map (target d) (ChartColimit.between e (l.symm ▸ b) (t.symm ▸ a))
  let f : Δ[0] ⟶ shape (Finset J) := SSet.yonedaEquiv.symm (vertex (root J))
  let p := Cocones.restrict (d:=d) f rfl
  obtain ⟨i,j,v⟩ := ChartColimit.point_faces (p.app _ e)
  have k := ChartColimit.post (X:=S) (Cocones.read (p.app _ e)) (show Witness S (S.δ 0 (Cocones.read (p.app _ e))) from
    v ▸ (show Witness S (p.app _ e).tip from w))
  have s (i : Fin 2) : (under (f ≫ d)).δ i (p.app _ e) = p.app _ ((under d).δ i e) :=
    (congrFun (p.naturality (SimplexCategory.δ i).op) e).symm
  erw [← i,← j,s,s,l,t] at k
  have evaluate (y : ConeData d 0) : Cocones.read (p.app _ y) = y.cells.app _ (vertex (root J)) :=
    (SSet.yonedaEquiv_comp f y.cells).trans
      (congrArg (y.cells.app _) (SSet.yonedaEquiv.apply_symm_apply _))
  erw [evaluate z,evaluate x] at k
  exact k.mp (r _)

/-- The distinguished leg detects the given cocone, including when the tail has no top. -/
theorem test (s : Finset J) (h : Reversible (tail s d)) (x : ConeData d 0) :
    IsColimitVertex d x ↔ Witness S (x.cells.app _ (vertex s)) := by
  constructor
  · intro a
    have l := root_leg h ((ApexCut.final_iff s d x).mp a)
    change Witness S (x.cells.app _ ((ApexCut.inclusion s).app _ (vertex _))) at l
    rw [show (ApexCut.inclusion s).app _ (vertex (root (ApexCut.Outside s))) = vertex s from
      ULift.ext _ _ (ComposableArrows.ext₀ (by change ApexCut.add s ∅ = s;simp [ApexCut.add]))] at l
    exact l
  intro l
  exact ApexCut.marked s d x h l (𝟙 _)

theorem preserved (s : Finset J) (h : Reversible (tail s d))
    {x : ConeData d 0} (a : IsColimitVertex d x) [SSet.Quasicategory T] (p : S ⟶ T) :
    IsColimitVertex _ (Spaces.applyCone p x) :=
  ApexCut.marked s d x h ((test s h x).mp a) p

theorem exists_absolute (s : Finset J) (h : Reversible (tail s d)) :
    ∃ x : ConeData d 0, IsColimitVertex d x ∧
      ∀ (Y : SSet.{u+1}) [SSet.Quasicategory Y] (p : S ⟶ Y),
        IsColimitVertex _ (Spaces.applyCone p x) := by
  obtain ⟨z,b,_⟩ := universal h
  obtain ⟨x,_,_,a⟩ := ApexCut.realize s d z b
  exact ⟨x,a,fun _ _ => preserved s h a⟩

end GLCFoundations.CutCore
