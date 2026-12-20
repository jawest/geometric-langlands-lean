import GLCWindowGlueRight
import GLCViableAdjust
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.WindowGlue
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Neighborhood (Window coneCondition)
open Overlap (view seen cut)
open SpaceBridge (Out)
variable {K S X P Y : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

open Overlap (Chart)
open Viable (Room)
variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
    {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}

/-- Prescribe a boundary a, an apex path family α, and old mixed cells
on an arbitrary subcomplex. No local initiality is assumed. -/
def Matches (u : Chart a α) : Prop :=
  ∃ F : Window K → Chart a α, (∀ i, (F i).dom = i.val) ∧ Monotone F ∧
    ∀ i, u.Agree (F i)

def Extends (u : Chart a α) : Prop :=
  ∃ H : P ⟶ Out b y, A.ι ≫ H = a ∧ H ≫ Maps.act (target d) b y = α ∧
    H ≫ cut u.dom b y = u.val

theorem restrict_all (u : Chart a α) (e : Extends u) : Matches u := by
  obtain ⟨H,l,r,g⟩ := e
  let F (i : Window K) : Chart a α := {
    dom := i.val
    val := H ≫ cut i.val b y
    tipEq := fun t x => congrArg Subtype.val (congrFun (NatTrans.congr_app r t) x)
    rel := by rw [← assoc,l] }
  refine ⟨F,fun _ => rfl,fun _ _ k => ⟨k,fun _ _ _ _ _ _ => rfl⟩,?_⟩
  intro i t x s z p q
  exact congrArg (fun v : (Out (seen u.dom b) (seen u.dom y)).obj t =>
    v.val.cells.app s ⟨z,p⟩) (congrFun (NatTrans.congr_app g.symm t) x)

variable [SSet.Quasicategory K] (h : coneCondition K)
include h

/-- A compatible system already has room for every finite test. -/
theorem room (F : Window K → Chart a α) (q : ∀ i, (F i).dom = i.val)
    (m : Monotone F) (i : Window K) : Room (F i) := by
  intro W test
  letI : Nonempty (Window K) := ⟨origin h⟩
  obtain ⟨j,jh⟩ := test (fun l : Window K => l.val) (Neighborhood.directed h) ⊤
    (fun t z _ => Neighborhood.covers h t z)
  rw [top_inf_eq] at jh
  obtain ⟨k,v,w⟩ := Neighborhood.directed h i j
  exact ⟨F k,m (show i ≤ k from v),by rw [q];exact jh.trans w⟩

theorem assemble (u : Chart a α) (e : Matches u) :
    ∃ z : Chart a α, u ≤ z ∧ Room z ∧ z.dom = ⊤ := by
  obtain ⟨F,q,m,c⟩ := e
  have dir : DirectedOn (· ≤ ·) (Set.range F) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨k,v,w⟩ := Neighborhood.directed h i j
    exact ⟨F k,Set.mem_range_self _,m (show i ≤ k from v),m (show j ≤ k from w)⟩
  obtain ⟨z,r,l,s⟩ := Viable.union (Set.range F) ⟨_,Set.mem_range_self (origin h)⟩ dir
    (by rintro _ ⟨i,rfl⟩; exact room h F q m i)
  have top : z.dom = ⊤ := by
    apply top_unique
    intro t x _
    obtain ⟨i,p⟩ := Neighborhood.covers h t x
    exact (s t x).mpr ⟨F i,Set.mem_range_self _,by rw [q];exact p⟩
  refine ⟨z,⟨by rw [top];exact le_top,?_⟩,r,top⟩
  intro t x j a' p w
  obtain ⟨_,⟨i,rfl⟩,k⟩ := (s j a').mp w
  exact (c i t x j a' p k).trans ((l _ (Set.mem_range_self i)).2 t x j a' k w)

theorem relative_iff (u : Chart a α) : Extends u ↔ Matches u := by
  refine ⟨restrict_all u,fun e => ?_⟩
  obtain ⟨z,p,_,q⟩ := assemble h u e
  let f : K ⟶ (z.dom : SSet) := Neighborhood.into (𝟙 K) (A:=z.dom)
    (fun _ _ => by rw [q];trivial)
  let R := restrict (d:=z.dom.ι ≫ d) f (e:=d) rfl
  refine ⟨z.val ≫ Maps.act R _ _,?_,?_,?_⟩
  · rw [← assoc,z.rel];rfl
  · apply NatTrans.ext
    funext t x
    exact Subtype.ext (z.tipEq t x)
  exact Viable.restrict_eq p

end GLCFoundations.WindowGlue
