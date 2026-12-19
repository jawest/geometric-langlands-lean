import GLCBranchRectData
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.BranchRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {J : Type}
open WalkingParallelFamily (one zero)

abbrev K (J : Type) := SSet.uliftFunctor.{u}.obj (CategoryTheory.nerve (WalkingParallelFamily J))

abbrev branch (i : J) : (zero : WalkingParallelFamily J) ⟶ one :=
  WalkingParallelFamily.Hom.line i

abbrev generator (i : J) : (K.{u} J) _⦋1⦌ := ULift.up (ComposableArrows.mk₁ (branch i))
abbrev leg (i : J) : Δ[1] ⟶ K.{u} J := yonedaEquiv.symm (generator i)

def node (a : WalkingParallelFamily J) (t : SimplexCategoryᵒᵖ) : (K.{u} J).obj t :=
  ULift.up ((CategoryTheory.Functor.const _).obj a)

def index : WalkingParallelFamily J ⥤ Fin 2 :=
  parallelFamily (fun _ => homOfLE (show (0 : Fin 2) ≤ 1 by decide))

def word (x : (K.{u} J).obj t) : (Δ[1] : SSet.{u}).obj t :=
  stdSimplex.objMk ⟨fun i => index.obj (x.down.obj i),
    fun _ _ h => leOfHom (index.map (x.down.map (homOfLE h)))⟩

def label : ∀ {a b : WalkingParallelFamily J}, WalkingParallelFamily.Hom J a b →
    J ⊕ WalkingParallelFamily J
  | _,_, .line i => .inl i
  | _,_, .id a => .inr a

abbrev tag (x : (K J).obj t) := label x.down.hom

def strip : J ⊕ WalkingParallelFamily J → ComposableArrows (WalkingParallelFamily J) 1
  | .inl i => ComposableArrows.mk₁ (branch i)
  | .inr a => (CategoryTheory.Functor.const _).obj a

theorem at_node {a b c : WalkingParallelFamily J}
    (f : WalkingParallelFamily.Hom J a b) (g : WalkingParallelFamily.Hom J b c) :
    (strip (label (WalkingParallelFamily.Hom.comp f g))).obj (index.obj b) = b := by
  cases f <;> cases g <;> rfl

theorem subinterval {a b c d : WalkingParallelFamily J}
    (f : WalkingParallelFamily.Hom J a b) (g : WalkingParallelFamily.Hom J b c)
    (h : WalkingParallelFamily.Hom J c d) :
    let z := label (WalkingParallelFamily.Hom.comp f (WalkingParallelFamily.Hom.comp g h))
    ∀ (e : (strip z).obj (index.obj b) = b) (v : (strip z).obj (index.obj c) = c),
      (strip z).map (index.map g) = eqToHom e ≫ (g : b ⟶ c) ≫ eqToHom v.symm := by
  cases f <;> cases g <;> cases h <;> intro z e v <;> rfl

theorem cover (x : (K.{u} J).obj t) :
    match tag x with
    | .inl i => (leg i).app t (word x) = x
    | .inr a => node a t = x := by
  have obj (i : Fin (t.unop.len + 1)) :
      (strip (tag x)).obj (index.obj (x.down.obj i)) = x.down.obj i := by
    unfold tag ComposableArrows.hom
    rw [x.down.map'_comp 0 i.val t.unop.len]
    exact at_node _ _
  have e : (word x).down.toOrderHom.monotone.functor ⋙ strip (tag x) = x.down := by
    apply ComposableArrows.ext obj
    intro i hi
    have l : tag x = label (x.down.map' 0 i ≫ x.down.map' i (i+1) ≫
        x.down.map' (i+1) t.unop.len) := by
      unfold tag ComposableArrows.hom
      rw [x.down.map'_comp 0 i t.unop.len, x.down.map'_comp i (i+1) t.unop.len]
    have m (z : J ⊕ WalkingParallelFamily J) (hz : z = tag x) :
        ∀ (e : (strip z).obj (index.obj (x.down.obj' i)) = x.down.obj' i)
          (v : (strip z).obj (index.obj (x.down.obj' (i+1))) = x.down.obj' (i+1)),
        (strip z).map (index.map (x.down.map' i (i+1))) =
          eqToHom e ≫ x.down.map' i (i+1) ≫ eqToHom v.symm := by
      rw [hz,l]
      exact subinterval _ _ _
    exact m _ rfl (obj ⟨i,by omega⟩) (obj ⟨i+1,by omega⟩)
  cases l : tag x with
  | inl i => rw [l] at e; apply ULift.ext; exact e
  | inr a => rw [l] at e; apply ULift.ext; exact e

end GLCFoundations.BranchRect
