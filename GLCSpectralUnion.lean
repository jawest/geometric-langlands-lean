import GLCSpectralNullTest
import Mathlib.Algebra.Colimit.Module

/-!
# Sequential unions of graded-split exterior dg inclusions

Use the module direct limit on total spaces. The graded retractions
are used for injectivity and separation. They need not commute with d.
-/

open CategoryTheory DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}

structure DGSequence (K : Type u) [Field K] where
  obj : ℕ → DG K
  inc : ∀ n, obj n ⟶ obj (n+1)
  proj : ∀ n, (obj (n+1)).V →ₗ[K] (obj n).V
  retract : ∀ n x, proj n ((inc n).val x) = x
  graded : ∀ n j, ∀ x ∈ (obj (n+1)).M.gr j, proj n x ∈ (obj n).M.gr j

variable (S : DGSequence k)

def seqTrans (i j : ℕ) (h : i ≤ j) : (S.obj i).V →ₗ[k] (S.obj j).V :=
  Nat.leRecOn (C := fun j => (S.obj i).V →ₗ[k] (S.obj j).V) h
    (fun {n} g => (S.inc n).val.comp g) LinearMap.id

theorem seq_self (i : ℕ) : seqTrans S i i le_rfl = LinearMap.id := by
  unfold seqTrans
  rw [Nat.leRecOn_self]

theorem seq_succ {i j : ℕ} (h : i ≤ j) :
    seqTrans S i (j+1) (by omega) = (S.inc j).val.comp (seqTrans S i j h) := by
  unfold seqTrans
  rw [Nat.leRecOn_succ h]

theorem seq_degree {i j : ℕ} (h : i ≤ j) (n : ℤ) (x : (S.obj i).V)
    (hx : x ∈ (S.obj i).M.gr n) : seqTrans S i j h x ∈ (S.obj j).M.gr n := by
  induction j, h using Nat.le_induction with
  | base => rw [seq_self]; exact hx
  | succ j h ih => rw [seq_succ S h]; exact (S.inc j).property.1 _ _ ih

abbrev seqSpace := Module.DirectLimit (fun i => (S.obj i).V) (seqTrans S)
abbrev seqOf (i : ℕ) := Module.DirectLimit.of k ℕ (fun i => (S.obj i).V) (seqTrans S) i

theorem seqOf_next (i : ℕ) (x : (S.obj i).V) :
    seqOf S (i+1) ((S.inc i).val x) = seqOf S i x := by
  have h : seqOf S (i+1) (seqTrans S i (i+1) (by omega) x) = seqOf S i x :=
    Module.DirectLimit.of_f
  rw [seq_succ S (le_refl i),seq_self] at h
  exact h

variable {V : Type u} [AddCommGroup V] [Module k V]
variable (g : ∀ i, (S.obj i).V →ₗ[k] V) (hg : ∀ i x, g (i+1) ((S.inc i).val x) = g i x)

include hg in
def seqLift : seqSpace S →ₗ[k] V :=
  Module.DirectLimit.lift k ℕ _ (seqTrans S) g (by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => rw [seq_self]; rfl
    | succ j h ih => rw [seq_succ S h,LinearMap.comp_apply,hg,ih])

theorem seqLift_of (i : ℕ) (x : (S.obj i).V) : seqLift S g hg (seqOf S i x) = g i x :=
  Module.DirectLimit.lift_of _ _ _

def seqBack (n : ℕ) : ∀ i, (S.obj i).V →ₗ[k] (S.obj n).V
  | 0 => seqTrans S 0 n (Nat.zero_le _)
  | i+1 => if h : i+1 ≤ n then seqTrans S (i+1) n h else (seqBack n i).comp (S.proj i)

theorem seqBack_le (n i : ℕ) (h : i ≤ n) : seqBack S n i = seqTrans S i n h := by
  cases i with
  | zero => rfl
  | succ i => rw [seqBack, dif_pos h]

theorem seqBack_comp (n i : ℕ) (x : (S.obj i).V) :
    seqBack S n (i+1) ((S.inc i).val x) = seqBack S n i x := by
  by_cases h : i+1 ≤ n
  · rw [seqBack_le S _ _ h,seqBack_le S _ _ (show i ≤ n by omega)]
    induction n,h using Nat.le_induction with
    | base => rw [seq_self,seq_succ S (le_refl i),seq_self]; rfl
    | succ n h ih =>
      rw [seq_succ S h,seq_succ S (show i ≤ n by omega),LinearMap.comp_apply,
        LinearMap.comp_apply,ih]
  · rw [seqBack,dif_neg h,LinearMap.comp_apply,S.retract]

theorem seqBack_degree (n i : ℕ) (j : ℤ) (x : (S.obj i).V) (hx : x ∈ (S.obj i).M.gr j) :
    seqBack S n i x ∈ (S.obj n).M.gr j := by
  induction i with
  | zero => exact seq_degree S _ _ _ hx
  | succ i ih =>
    rw [seqBack]
    split
    · exact seq_degree S _ _ _ hx
    · exact ih _ (S.graded _ _ _ hx)

def seqProj (n : ℕ) := seqLift S (seqBack S n) (seqBack_comp S n)

theorem seqProj_of (i : ℕ) (x : (S.obj i).V) : seqProj S i (seqOf S i x) = x := by
  rw [seqProj,seqLift_of,seqBack_le S i i le_rfl,seq_self]
  rfl

theorem seqOf_injective (i : ℕ) : Function.Injective (seqOf S i) :=
  Function.LeftInverse.injective (seqProj_of S i)

def seqGr (j : ℤ) : Submodule k (seqSpace S) where
  carrier := {x | ∃ i, ∃ a ∈ (S.obj i).M.gr j, seqOf S i a = x}
  zero_mem' := ⟨0,0,Submodule.zero_mem _,map_zero _⟩
  add_mem' := by
    rintro x y ⟨i,a,ha,rfl⟩ ⟨l,b,hb,rfl⟩
    refine ⟨max i l,_,Submodule.add_mem _ (seq_degree S (le_max_left i l) _ _ ha)
      (seq_degree S (le_max_right i l) _ _ hb),?_⟩
    rw [map_add]
    exact congrArg₂ (· + ·) Module.DirectLimit.of_f Module.DirectLimit.of_f
  smul_mem' := by
    rintro r x ⟨i,a,ha,rfl⟩
    exact ⟨i,r • a,Submodule.smul_mem _ r ha,map_smul _ _ _⟩

def seqD := seqLift S (fun i => (seqOf S i).comp (S.obj i).M.diff) (by
  intro i x
  rw [LinearMap.comp_apply,← (S.inc i).property.2.2,seqOf_next]
  rfl)

def seqA := seqLift S (fun i => (seqOf S i).comp (S.obj i).M.act) (by
  intro i x
  rw [LinearMap.comp_apply,← (S.inc i).property.2.1,seqOf_next]
  rfl)

theorem seqD_of (i : ℕ) (x : (S.obj i).V) : seqD S (seqOf S i x) =
    seqOf S i ((S.obj i).M.diff x) := seqLift_of _ _ _ _ _

theorem seqA_of (i : ℕ) (x : (S.obj i).V) : seqA S (seqOf S i x) =
    seqOf S i ((S.obj i).M.act x) := seqLift_of _ _ _ _ _

abbrev dgUnion : DG k where
  V := seqSpace S
  M := {
    gr := seqGr S
    diff := seqD S
    act := seqA S
    up := by
      rintro j _ ⟨i,x,hx,rfl⟩
      exact ⟨i,_,(S.obj i).M.up _ _ hx,(seqD_of S i x).symm⟩
    down := by
      rintro j _ ⟨i,x,hx,rfl⟩
      exact ⟨i,_,(S.obj i).M.down _ _ hx,(seqA_of S i x).symm⟩
    dd := by
      intro x
      obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
      rw [seqD_of,seqD_of,(S.obj i).M.dd,map_zero]
    aa := by
      intro x
      obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
      rw [seqA_of,seqA_of,(S.obj i).M.aa,map_zero]
    da := by
      intro x
      obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
      rw [seqA_of,seqD_of,seqD_of,seqA_of,(S.obj i).M.da,map_neg] }
  generate := by
    intro R hz ha hg x
    obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
    exact (S.obj i).generate (fun t => R (seqOf S i t)) (by simpa)
      (fun x y u v => by simpa only [map_add] using ha _ _ u v) (fun j t ht => hg j _ ⟨i,t,ht,rfl⟩) a
  separate := by
    rintro j _ ⟨i,a,ha,rfl⟩ h
    have he : a = 0 := by
      apply (S.obj i).separate j _ ha
      intro l hl
      have e := h (l.comp (seqProj S i)) (by
        rintro m hm _ ⟨n,b,hb,rfl⟩
        rw [LinearMap.comp_apply,seqProj,seqLift_of]
        exact hl m hm _ (seqBack_degree S _ _ _ _ hb))
      rwa [LinearMap.comp_apply,seqProj_of] at e
    rw [he,map_zero]

def unionIn (i : ℕ) : S.obj i ⟶ dgUnion S :=
  ⟨seqOf S i, fun _ x hx => ⟨i,x,hx,rfl⟩,
    fun x => (seqA_of S i x).symm,fun x => (seqD_of S i x).symm⟩

theorem union_next (i : ℕ) : S.inc i ≫ unionIn S (i+1) = unionIn S i :=
  Subtype.ext (LinearMap.ext (seqOf_next S i))


variable (p : ∀ i, S.obj i ⟶ X) (hp : ∀ i, S.inc i ≫ p (i+1) = p i)

include hp in
def unionDesc : dgUnion S ⟶ X :=
  ⟨seqLift S (fun i => (p i).val) (fun i x =>
    DFunLike.congr_fun (congrArg Subtype.val (hp i)) x), by
    refine ⟨?_,?_,?_⟩
    · rintro j _ ⟨i,x,hx,rfl⟩
      rw [seqLift_of]
      exact (p i).property.1 _ _ hx
    · intro x
      obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
      rw [show (dgUnion S).M.act = seqA S from rfl,seqA_of,seqLift_of,seqLift_of]
      exact (p i).property.2.1 a
    · intro x
      obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
      rw [show (dgUnion S).M.diff = seqD S from rfl,seqD_of,seqLift_of,seqLift_of]
      exact (p i).property.2.2 a⟩

theorem unionDesc_of (i : ℕ) (x : (S.obj i).V) :
    (unionDesc S p hp).val (seqOf S i x) = (p i).val x := by
  unfold unionDesc
  rw [seqLift_of]

theorem union_ext (f g : dgUnion S ⟶ X) (h : ∀ i, unionIn S i ≫ f = unionIn S i ≫ g) :
    f = g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
  exact DFunLike.congr_fun (congrArg Subtype.val (h i)) a

theorem union_null (h0 : nullTest (S.obj 0))
    (hs : ∀ i, ∀ {B : DG k}, acyclic B.M → ∀ F : S.obj (i+1) ⟶ B,
      ∀ H : Primitive (S.inc i ≫ F), ∃ G : Primitive F, ∀ x, G.h ((S.inc i).val x) = H.h x) :
    nullTest (dgUnion S) := by
  intro B hB F
  let T (i : ℕ) := Primitive (unionIn S i ≫ F)
  have step (i : ℕ) (h : T i) : ∃ g : T (i+1), ∀ x, g.h ((S.inc i).val x) = h.h x := by
    have e : S.inc i ≫ unionIn S (i+1) ≫ F = unionIn S i ≫ F := by
      rw [← Category.assoc, union_next]
    let hh : Primitive (S.inc i ≫ unionIn S (i+1) ≫ F) :=
      ⟨h.h,h.degree,h.act,by rw [e]; exact h.eqn⟩
    exact hs i hB _ hh
  let G : ∀ i, T i := Nat.rec (motive := T) (h0 hB (unionIn S 0 ≫ F)).some
    (fun i h => (step i h).choose)
  have compat (i : ℕ) (x : (S.obj i).V) : (G (i+1)).h ((S.inc i).val x) = (G i).h x :=
    (step i (G i)).choose_spec x
  let t := seqLift S (fun i => (G i).h) compat
  have ht (i : ℕ) (a : (S.obj i).V) : t (seqOf S i a) = (G i).h a := seqLift_of _ _ _ _ _
  refine ⟨⟨t,?_,?_,?_⟩⟩
  · rintro j _ ⟨i,a,ha,rfl⟩
    rw [ht]
    exact (G i).degree _ _ ha
  · intro x
    obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
    rw [show (dgUnion S).M.act = seqA S from rfl,seqA_of,ht,ht]
    exact (G i).act a
  · intro x
    obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of x
    rw [show (dgUnion S).M.diff = seqD S from rfl,seqD_of,ht,ht]
    exact (G i).eqn a

end
end GLCSpectral
