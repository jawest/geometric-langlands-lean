import GLCDoubleRectTest
import GLCOrdSupport
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

/-- A diagram on a downward closed family of finite faces. Values
include all degenerate parametrizations and all their operators. -/
structure Family (S : SSet.{u}) where
  dom : Finset ℕ → Prop
  down : ∀ {A B}, dom A → B ⊆ A → dom B
  val : ∀ {t} (x : Word.{0} t), dom (nodes x) → S.obj t
  nat : ∀ {t s} (l : t ⟶ s) (x : Word.{0} t) (h : dom (nodes x)),
    val (naturals.map l x) (down h (monotone_nodes x l)) = S.map l (val x h)

namespace Family
variable {F G H : Family S}

def Extends (F G : Family S) : Prop :=
  (∀ {A}, F.dom A → G.dom A) ∧
    ∀ {t} (x : Word t) (h : F.dom (nodes x)) (k : G.dom (nodes x)), G.val x k = F.val x h

theorem Extends.refl (F : Family S) : F.Extends F := ⟨fun h => h,fun _ _ _ => rfl⟩

theorem Extends.trans (a : F.Extends G) (b : G.Extends H) : F.Extends H :=
  ⟨fun h => b.1 (a.1 h),fun x h k => (b.2 x (a.1 h) k).trans (a.2 x h _)⟩

def Agree (F G : Family S) := ∀ {t} (x : Word t) (h : F.dom (nodes x)) (k : G.dom (nodes x)),
    F.val x h = G.val x k

def chooseVal (F G : Family S) (x : Word t) (h : F.dom (nodes x) ∨ G.dom (nodes x)) :=
  if b : F.dom (nodes x) then F.val x b else G.val x (h.resolve_left b)

theorem left (F G : Family S) (x : Word t) (a : F.dom (nodes x)) :
    F.chooseVal G x (.inl a) = F.val x a := dif_pos a

theorem right (e : F.Agree G) (x : Word t) (b : G.dom (nodes x)) :
    F.chooseVal G x (.inr b) = G.val x b := by
  unfold chooseVal
  split
  next a => exact e x a b
  rfl

def merge (F G : Family S) (e : F.Agree G) : Family S where
  dom A := F.dom A ∨ G.dom A
  down h l := h.imp (fun a => F.down a l) (fun b => G.down b l)
  val := F.chooseVal G
  nat l x h := by
    rcases h with a|b
    · exact (left F G _ (F.down a (monotone_nodes x l))).trans
        ((F.nat l x a).trans (congrArg (S.map l) (left F G x a).symm))
    exact (right e _ (G.down b (monotone_nodes x l))).trans
      ((G.nat l x b).trans (congrArg (S.map l) (right e x b).symm))

theorem merge_left (e : F.Agree G) : F.Extends (F.merge G e) :=
  ⟨fun a => .inl a,fun x a _ => left F G x a⟩

theorem merge_right (e : F.Agree G) : G.Extends (F.merge G e) :=
  ⟨fun b => .inr b,fun x b _ => right e x b⟩

theorem val_eq (F : Family S) {x y : Word t} (a : F.dom (nodes x)) (b : F.dom (nodes y))
    (e : x = y) : F.val x a = F.val y b := by subst y; rfl

end Family

end GLCFoundations.ChainRect
