import GLCSpectralExact

/-!
# Finite exterior cells, cones and derived retracts

Use finite constructions from the free object by shifts, strict cones
and retracts in the localization at quasi-isomorphisms. Finite sums are
built using split signed cones. In particular the original all-degrees
attachment construction belongs to this class for finite batches and
finite filtrations starting at zero.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}


inductive FiniteConstruction : DG k → Prop
  | free : FiniteConstruction (regular k)
  | shift {A : DG k} (n : ℤ) : FiniteConstruction A → FiniteConstruction (translated n A)
  | cone {A B : DG k} (f : A ⟶ B) :
      FiniteConstruction A → FiniteConstruction B → FiniteConstruction (dgCone f)
  | retract {A B : DG k} (r : Retract ((qis k).Q.obj A) ((qis k).Q.obj B)) :
      FiniteConstruction B → FiniteConstruction A

theorem empty_finite (K : Type u) [Field K] : FiniteConstruction (emptyDG K) := by
  have r : Retract (emptyDG K) (regular K) :=
    ⟨dgZero K _ _,dgZero K _ _,Subtype.ext (LinearMap.ext (fun _ => Subsingleton.elim _ _))⟩
  exact .retract (r.map (qis K).Q) .free

/-- A binary sum, expressed by the signed cone of a zero map. -/
abbrev splitCone (X Y : DG k) := dgCone (dgZero k (translated (-1) Y) X)

def splitRight (X Y : DG k) : Y ⟶ splitCone X Y :=
  ⟨LinearMap.inr k _ _,by
    refine ⟨?_,?_,?_⟩
    · intro j y hy
      refine ⟨Submodule.zero_mem _,?_⟩
      change y ∈ Y.M.gr (j+1+ -1)
      rwa [show j+1+ -1 = j by omega]
    · intro y
      change (0,Y.M.act y) = (X.M.act 0,-(sign k (-1) • Y.M.act y))
      simp [sign]
    · intro y
      change (0,Y.M.diff y) = (X.M.diff 0 + 0,-(sign k (-1) • Y.M.diff y))
      simp [sign]⟩

def splitDesc (f : X ⟶ Z) (g : Y ⟶ Z) : splitCone X Y ⟶ Z :=
  ⟨f.val.coprod g.val,by
    refine ⟨?_,?_,?_⟩
    · rintro j ⟨x,y⟩ ⟨hx,hy⟩
      change y ∈ Y.M.gr (j+1+ -1) at hy
      rw [show j+1+ -1 = j by omega] at hy
      exact Submodule.add_mem _ (f.property.1 _ _ hx) (g.property.1 _ _ hy)
    · rintro ⟨x,y⟩
      change f.val (X.M.act x) + g.val (-(sign k (-1) • Y.M.act y)) = Z.M.act (f.val x + g.val y)
      simp [sign,f.property.2.1,g.property.2.1]
    · rintro ⟨x,y⟩
      change f.val (X.M.diff x + 0) + g.val (-(sign k (-1) • Y.M.diff y)) =
        Z.M.diff (f.val x + g.val y)
      simp [sign,f.property.2.2,g.property.2.2]⟩

theorem splitLeft_fac (f : X ⟶ Z) (g : Y ⟶ Z) :
    coneLeg (dgZero k (translated (-1) Y) X) ≫ splitDesc f g = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change f.val x + g.val 0 = _
  rw [map_zero,add_zero]

theorem splitRight_fac (f : X ⟶ Z) (g : Y ⟶ Z) :
    splitRight X Y ≫ splitDesc f g = g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  change f.val 0 + g.val y = _
  rw [map_zero,zero_add]

variable {I : Type u} [DecidableEq I] (B : I → DG k)

theorem finite_sum [Finite I] (hb : ∀ i, FiniteConstruction (B i)) :
    FiniteConstruction (dgSum B) := by
  have aux (S : Finset I) : ∃ T : DG k, FiniteConstruction T ∧ ∃ p : T ⟶ dgSum B,
      ∀ i ∈ S, ∃ u : B i ⟶ T, u ≫ p = dgIn B i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨emptyDG k,empty_finite k,dgZero k _ _,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨T,hT,p,hp⟩ := ih
      refine ⟨splitCone T (B i),.cone _ (.shift (-1) (hb i)) hT,
        splitDesc p (dgIn B i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact ⟨splitRight T _,splitRight_fac _ _⟩
      · obtain ⟨v,hv⟩ := hp j h
        exact ⟨v ≫ coneLeg _,by rw [Category.assoc,splitLeft_fac,hv]⟩
  letI := Fintype.ofFinite I
  obtain ⟨T,hT,p,hp⟩ := aux Finset.univ
  choose u hu using fun i => hp i (Finset.mem_univ i)
  have r : Retract (dgSum B) T := ⟨dgDesc B u,p,by
    apply dg_ext B
    intro i
    rw [← Category.assoc,dg_fac,hu,Category.comp_id]⟩
  exact .retract (r.map (qis k).Q) hT

/-- A finite filtration with a finite family of arbitrary-degree free
generators at each step, using the actual attaching cycles. -/
inductive CellFiltration : ℕ → DG k → Prop
  | start : CellFiltration 0 (emptyDG k)
  | add {A B : DG k} {n : ℕ} {J : Type u} [DecidableEq J] [Finite J]
      {f : A ⟶ B} (c : J → Attachment f) :
      CellFiltration n A → CellFiltration (n+1) (attached c)

theorem filtration_finite {n : ℕ} (h : CellFiltration n X) : FiniteConstruction X := by
  induction h with
  | start => exact empty_finite k
  | add c _ ih =>
    apply FiniteConstruction.cone (attachMap c) _ ih
    exact finite_sum (sources c) (fun i => .shift _ .free)

theorem periodCone_finite (K : Type u) [Field K] : FiniteConstruction (periodCone K) := by
  let e := periodConeIso K (qis K).Q
  exact .retract ⟨e.inv,e.hom,e.inv_hom_id⟩ (.shift 1 .free)

end
end GLCSpectral
