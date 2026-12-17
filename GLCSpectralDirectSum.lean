import GLCSpectralContrast

/-!
# Direct sums of exterior dg modules

The total space is a dependent direct sum. Both the differential and the
action are componentwise. Strict maps and signed homotopies assemble on
finite-support inputs.
-/

open CategoryTheory DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {k : Type u} [Field k] {X Y Z : DG k}

open CategoryTheory.Limits
variable {I : Type u} (F : I → DG k)

abbrev totalSum := ⨁ i, (F i).V

def sumGr (j : ℤ) : Submodule k (totalSum F) where
  carrier := {x | ∀ i, x i ∈ (F i).M.gr j}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hx hy i => Submodule.add_mem _ (hx i) (hy i)
  smul_mem' := fun r _ hx i => Submodule.smul_mem _ r (hx i)

variable [DecidableEq I]

abbrev enter (i : I) : (F i).V →ₗ[k] totalSum F :=
  DirectSum.lof k I (fun j => (F j).V) i

theorem enter_gr (i : I) (j : ℤ) (x : (F i).V) (hx : x ∈ (F i).M.gr j) :
    enter F i x ∈ sumGr F j := by
  intro m
  rw [enter, DirectSum.lof_eq_of]
  by_cases h : i = m
  · subst m; rw [DirectSum.of_eq_same]; exact hx
  · rw [DirectSum.of_eq_of_ne (β := fun a => (F a).V) i m x h]
    exact Submodule.zero_mem _

abbrev dgSum : DG k where
  V := totalSum F
  M := {
    gr := sumGr F
    diff := DirectSum.lmap (fun i => (F i).M.diff)
    act := DirectSum.lmap (fun i => (F i).M.act)
    up := fun _ _ hx i => (F i).M.up _ _ (hx i)
    down := fun _ _ hx i => (F i).M.down _ _ (hx i)
    dd := fun x => DirectSum.ext _ (fun i => (F i).M.dd (x i))
    aa := fun x => DirectSum.ext _ (fun i => (F i).M.aa (x i))
    da := fun x => DirectSum.ext _ (fun i => (F i).M.da (x i)) }
  generate := by
    intro R hz ha hg x
    induction x using DirectSum.induction_on with
    | zero => exact hz
    | add x y hx hy => exact ha _ _ hx hy
    | of i a =>
      exact (F i).generate (fun t => R (enter F i t)) (by simpa)
        (fun x y u v => by simpa only [map_add] using ha _ _ u v)
        (fun j t ht => hg j _ (enter_gr F i j t ht)) a
  separate := by
    intro j x hx h
    apply DirectSum.ext
    exact fun i => (F i).separate _ _ (hx i) (fun l hl =>
      h (l.comp (DirectSum.component k I (fun a => (F a).V) i))
        (fun m hm y hy => hl m hm _ (hy i)))

def dgIn (i : I) : F i ⟶ dgSum F :=
  ⟨enter F i, enter_gr F i,
    fun x => (DirectSum.lmap_lof (fun m => (F m).M.act) i x).symm,
    fun x => (DirectSum.lmap_lof (fun m => (F m).M.diff) i x).symm⟩

def dgOut (i : I) : dgSum F ⟶ F i :=
  ⟨DirectSum.component k I (fun a => (F a).V) i, fun _ _ h => h i, fun _ => rfl, fun _ => rfl⟩

theorem enter_act (i : I) (x : (F i).V) :
    (dgSum F).M.act (enter F i x) = enter F i ((F i).M.act x) :=
  ((dgIn F i).property.2.1 x).symm

theorem enter_diff (i : I) (x : (F i).V) :
    (dgSum F).M.diff (enter F i x) = enter F i ((F i).M.diff x) :=
  ((dgIn F i).property.2.2 x).symm

def collectMaps (t : ∀ i, (F i).V →ₗ[k] X.V) : totalSum F →ₗ[k] X.V :=
  DirectSum.toModule k I X.V t

theorem collect_enter (t : ∀ i, (F i).V →ₗ[k] X.V) (i : I) (x : (F i).V) :
    collectMaps (X := X) F t (enter F i x) = t i x :=
  DirectSum.toModule_lof k (φ := t) i x

theorem collect_degree {p q : ℤ} (t : ∀ i, (F i).V →ₗ[k] X.V)
    (h : ∀ i, ∀ x ∈ (F i).M.gr p, t i x ∈ X.M.gr q) (x : totalSum F) (hx : x ∈ sumGr F p) :
    collectMaps (X := X) F t x ∈ X.M.gr q := by
  classical
  have e : ∑ i ∈ x.support, enter F i (x i) = x := DFinsupp.sum_single
  rw [← e, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [collect_enter]
  exact h i _ (hx i)

def dgDesc (f : ∀ i, F i ⟶ X) : dgSum F ⟶ X :=
  ⟨collectMaps (X := X) F (fun i => (f i).val), by
    refine ⟨fun j => collect_degree F _ (fun i => (f i).property.1 j), ?_, ?_⟩
    · intro x
      induction x using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | of i x =>
        change collectMaps (X := X) F (fun a => (f a).val) ((dgSum F).M.act (enter F i x)) =
          X.M.act (collectMaps (X := X) F (fun a => (f a).val) (enter F i x))
        rw [enter_act, collect_enter, collect_enter, (f i).property.2.1]
    · intro x
      induction x using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | of i x =>
        change collectMaps (X := X) F (fun a => (f a).val) ((dgSum F).M.diff (enter F i x)) =
          X.M.diff (collectMaps (X := X) F (fun a => (f a).val) (enter F i x))
        rw [enter_diff, collect_enter, collect_enter, (f i).property.2.2]⟩

theorem dg_fac (f : ∀ i, F i ⟶ X) (i : I) : dgIn F i ≫ dgDesc F f = f i := by
  apply Subtype.ext
  apply LinearMap.ext
  exact collect_enter (X := X) F (fun i => (f i).val) i

theorem dg_ext (f g : dgSum F ⟶ X) (h : ∀ i, dgIn F i ≫ f = dgIn F i ≫ g) : f = g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of i x => exact DFunLike.congr_fun (congrArg Subtype.val (h i)) x

def dgSumColimit : IsColimit (Cofan.mk (dgSum F) (dgIn F)) :=
  mkCofanColimit _ (fun t => dgDesc F t.inj) (fun t => dg_fac F t.inj)
    (fun t m h => dg_ext F m _ (fun i => (h i).trans (dg_fac F t.inj i).symm))

theorem dgSum_ht (f g : dgSum F ⟶ X)
    (e : ∀ i, DGht (dgIn F i ≫ f) (dgIn F i ≫ g)) : DGht f g := by
  unfold DGht at e
  choose t ht ha hd using e
  let T := collectMaps (X := X) F t
  have eq := collect_enter (X := X) F t
  refine ⟨T, fun j => collect_degree F _ (fun i => ht i j), ?_, ?_⟩
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | of i x =>
      change T ((dgSum F).M.act (enter F i x)) = -X.M.act (T (enter F i x))
      rw [enter_act, show T = collectMaps (X := X) F t from rfl, eq, eq, ha]
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm, hx, hy]
      abel
    | of i x =>
      change X.M.diff (T (enter F i x)) + T ((dgSum F).M.diff (enter F i x)) = _
      rw [enter_diff, show T = collectMaps (X := X) F t from rfl, eq, eq]
      exact hd i x

end
end GLCSpectral
