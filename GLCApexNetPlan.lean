import GLCApexNetExtend
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.ApexNet
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open Span.Under (D drop D_face)
open Neighborhood (Window)
open Cylinder (Cell)
variable {K S P X : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {x : Local d} {p : P ⟶ Index K}

/-- The flag comparisons, including their cocone legs, in all degrees. -/
structure Plan (x : Local d) (p : P ⟶ Index K) where
  val : ∀ {t} (z : P.obj t), ∀ i : Window K, i ≤ first p z → (U d i).obj t
  lower : ∀ {t} (z : P.obj t) {i j} (e : i ≤ j) (l : j ≤ first p z),
    (cut d e).app t (val z j l) = val z i (e.trans l)
  nat : ∀ {t s} (θ : t ⟶ s) z i (l : i ≤ first p z),
    val (P.map θ z) i (l.trans (step p θ z)) = (U d i).map θ (val z i l)
  base : ∀ (z : P _⦋0⦌) i (l : i ≤ first p z),
    val z i l = (cut d l).app _ (x.atW (first p z))

namespace Plan

theorem complete (a : Draft x p) :
    ∃ b : Plan x p, ∀ t z (h : z ∈ a.dom.obj t) i l, b.val z i l = a.val z h i l := by
  obtain ⟨b,le,h⟩ := a.extend
  exact ⟨⟨fun {t} z => b.val z (h t z),fun z => b.lower z _,fun θ z => b.nat θ z _,
    fun z => b.base z _⟩,le.choose_spec⟩

/-- Relative lifting over an arbitrary subcomplex of the flag parameter.
All extensions use the original system of local colimit vertices. -/
theorem relative (A : P.Subcomplex) (a : Plan x (A.ι ≫ p)) :
    ∃ b : Plan x p, ∀ t (z : A.obj t) i l, b.val z.val i l = a.val z i l := by
  let q : Draft x p := {
    dom := A
    val z h := a.val ⟨z,h⟩
    lower z h := a.lower ⟨z,h⟩
    nat θ z h := a.nat θ ⟨z,h⟩
    base z h := a.base ⟨z,h⟩ }
  obtain ⟨b,e⟩ := complete q
  exact ⟨b,fun t z => e t z.val z.property⟩

def choose (x : Local d) (p : P ⟶ Index K) : Plan x p := (complete (Draft.empty x p)).choose

variable (a : Plan x p)

def apex : P ⟶ S where
  app _ z := (a.val z (first p z) le_rfl).tip
  naturality := by
    intro t s θ
    funext z
    exact (congrArg ConeData.tip (a.lower (P.map θ z) (step p θ z) le_rfl)).trans
      (congrArg ConeData.tip (a.nat θ z _ le_rfl))

theorem at_vertex (z : P _⦋0⦌) : a.apex.app _ z = (x.atW (first p z)).tip :=
  congrArg ConeData.tip (a.base z _ le_rfl)

theorem at_simplex (z : P.obj t) i (l : i ≤ first p z) :
    (a.val z i l).tip = a.apex.app _ z :=
  (congrArg ConeData.tip (a.lower z l le_rfl)).symm

def pull {M : SSet.{u+1}} (f : M ⟶ P) : Plan x (f ≫ p) where
  val z := a.val (f.app _ z)
  lower z := a.lower (f.app _ z)
  nat θ z i l := by
    have e := FunctorToTypes.naturality _ _ f θ z
    have h : i ≤ first p (P.map θ (f.app _ z)) := l.trans (step p θ (f.app _ z))
    have r (y : P.obj _) (k : i ≤ first p y) (g : y = P.map θ (f.app _ z)) :
        a.val y i k = a.val _ i h := by subst y; rfl
    exact (r _ _ e).trans (a.nat θ _ _ l)
  base z := a.base (f.app _ z)

theorem pull_apex {M : SSet.{u+1}} (f : M ⟶ P) : (a.pull f).apex = f ≫ a.apex := rfl

end Plan

end GLCFoundations.ApexNet
