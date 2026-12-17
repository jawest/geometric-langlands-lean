import GLCSweepSample
import GLCSweepInverse

/-! # A simplicial cylinder on the actual fixed-target cocones -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

open PathExtension EndpointPath
variable (τ : Prism.Time n)

def recipe : Recipe T X n where
  map d i j := {
    app _ a := value T X c d τ a
    naturality _ _ θ := by funext a; exact value_map T X c d τ a θ }
  before := by intro p d i i' j t b a; exact value_base T X c d τ b a (arrow X d b)
  after := by intro p d i j j' t a b; exact value_tail T X c d τ a b

theorem compat (g : ⦋m⦌ ⟶ ⦋n⦌) :
    Compatible T X (recipe T X c τ) (recipe T X ((fiber T X).map g.op c) (g ≫ τ)) g :=
  by intro p q d f i j t a; exact value_reindex T X c d τ f g a

theorem self : Compatible T X (recipe T X c τ) (recipe T X c τ) (𝟙 ⦋n⦌) := by
  have h : Compatible T X (recipe T X c τ) (recipe T X ((fiber T X).map (𝟙 ⦋n⦌).op c) (𝟙 _ ≫ τ)) (𝟙 ⦋n⦌) := compat T X c τ _
  rw [op_id,FunctorToTypes.map_id_apply,Category.id_comp] at h
  exact @h

def atTime := build T X (recipe T X c τ) (self T X c τ)

theorem atTime_map (g : ⦋m⦌ ⟶ ⦋n⦌) :
    atTime T X ((fiber T X).map g.op c) (g ≫ τ) = (fiber T X).map g.op (atTime T X c τ) :=
  build_map T X _ (self T X c τ) g _ (self T X _ _) (compat T X c τ g)

theorem read_time (a : (cross i j).obj t) :
    read T X (atTime T X c τ) d a = value T X c d τ a :=
  read_build T X _ d (self T X c τ) a

def cylinder : fiber T X ⊗ I ⟶ fiber T X where
  app t z := atTime T X (n := t.unop.len) z.1 z.2.down
  naturality s t θ := by
    funext z
    exact atTime_map T X (n := s.unop.len) z.1 z.2.down (arr θ.unop)

theorem value_zero (a : (cross i j).obj t) :
    value T X c d (SimplexCategory.const _ _ 0) a = read T X c d a := by
  let A := M T X (atStage X d i)
  have h : sampled T X c d (m := t.unop.len) a (SimplexCategory.const _ _ 0) =
      (embed (underlying A)).app t (read T X c d a) := by
    apply Family.ext
    funext x
    apply NatTrans.ext
    funext s w
    exact (congrArg (read T X c d (t := s)) (sweep_zero (m := t.unop.len)
      (l := s.unop.len) a w)).trans (read_map T X c d a (cut w).op)
  exact (congrArg ((Integration.retract A).app t) h).trans
    (congrFun (NatTrans.congr_app (Integration.embed_retract A) t) (read T X c d a))

theorem zero : atTime T X c (SimplexCategory.const _ _ 0) = c := by
  apply Sweep.ext
  intro p d i j t a
  rw [read_time,value_zero]

theorem start : endpoint (fiber T X) 0 ≫ cylinder T X = 𝟙 _ := by
  apply NatTrans.ext
  funext t w
  exact zero T X (n := t.unop.len) w

end GLCFoundations.FieldStages.Weights.Sweep
