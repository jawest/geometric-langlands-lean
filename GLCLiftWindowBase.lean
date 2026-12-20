import GLCReturnWindowTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}

/- We use the relative cell construction of GLCApexNetBase, Solve,
Cell and Extend with two changes. A flag now carries its principal
lower ideal and the initial object may vary between distinct parameter
vertices lying above the very same ideal. -/
abbrev Down (i : J) := Set.Iic i

def inc (i : J) : Down i ⥤ J where
  obj x := x.val
  map f := homOfLE (leOfHom f)

def into {i j : J} (h : i ≤ j) : Down i ⥤ Down j where
  obj x := ⟨x.val,le_trans (show x.val ≤ i from x.property) h⟩
  map f := homOfLE (leOfHom f)

abbrev U (d : shape J ⟶ S) (i : J) := under (act (inc i) ≫ d)
abbrev cut (d : shape J ⟶ S) {i j : J} (h : i ≤ j) : U d j ⟶ U d i :=
  Cocones.restrict (act (into h)) rfl

def first (p : P ⟶ shape J) (z : P.obj t) := (p.app t z).down.obj 0

theorem step (p : P ⟶ shape J) (θ : t ⟶ s) (z : P.obj t) :
    first p z ≤ first p (P.map θ z) := by
  unfold first
  rw [FunctorToTypes.naturality]
  exact leOfHom ((p.app t z).down.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))

theorem first_start (p : P ⟶ shape J) (z : P _⦋n⦌) : first p (start z) = first p z := by
  unfold first start
  rw [FunctorToTypes.naturality]
  rfl

structure Local (d : shape J ⟶ S) (p : P ⟶ shape J) where
  atW : ∀ z : P _⦋0⦌, U d (first p z) _⦋0⦌
  initial : ∀ z, IsColimitVertex _ (atW z)

variable {d : shape J ⟶ S} {p : P ⟶ shape J}

theorem Local.at_eq (x : Local d p) {i : J} {a b : P _⦋0⦌}
    (h : i ≤ first p a) (g : i ≤ first p b) (e : a = b) :
    (cut d h).app _ (x.atW a) = (cut d g).app _ (x.atW b) := by subst b; rfl

structure Draft (x : Local d p) where
  dom : P.Subcomplex
  val : ∀ {t} (z : P.obj t), z ∈ dom.obj t → ∀ i : J, i ≤ first p z → (U d i).obj t
  lower : ∀ {t} z (hz : z ∈ dom.obj t) {i j} (e : i ≤ j) (l : j ≤ first p z),
    (cut d e).app t (val z hz j l) = val z hz i (e.trans l)
  nat : ∀ {t s} (θ : t ⟶ s) z (hz : z ∈ dom.obj t) i (l : i ≤ first p z),
    val (P.map θ z) (dom.map θ hz) i (l.trans (step p θ z)) = (U d i).map θ (val z hz i l)
  base : ∀ (z : P _⦋0⦌) hz i (l : i ≤ first p z),
    val z hz i l = (cut d l).app _ (x.atW z)


end GLCFoundations.LiftWindow
