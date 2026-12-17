import GLCSweepCylinder

/-! # Relative to the full section of weighted families -/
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
open Right.Prism
variable {x y : V.{u} m}
variable (a : (cross i j) _⦋m⦌) (τ : Prism.Time n) (b : (Right.leg x) _⦋l⦌)

open PathExtension EndpointPath
variable (z : (BK.total T X) _⦋n⦌)

theorem read_cuts (a b : (cross i j).obj t) (e : ∀ w, cuts (a.obj w) = cuts (b.obj w)) :
    readEnd T X z d a = readEnd T X z d b := by
  have h : descent X d a = descent X d b := by
    apply flag_ext X
    intro r
    change atStage X d (cuts (a.obj r.rev)).1 = atStage X d (cuts (b.obj r.rev)).1
    rw [e]
  have g : time a = time b := by
    apply ULift.ext
    change (_ : t.unop ⟶ ⦋n⦌) = _
    ext r : 3
    change (cuts (a.obj r.rev)).2.down = (cuts (b.obj r.rev)).2.down
    rw [e]
  rw [readEnd,readEnd,h,g]

theorem section_sweep :
    read T X (fromEnd T X z) d (sweep a τ b) =
      ((M T X (atStage X d i)).map (cut b).op).hom (readEnd T X z d a) := by
  rw [read_section,← readEnd_map]
  exact read_cuts T X d z _ _ (fun w => sweep_cuts a τ b (ULift.up w))

theorem value_section (a : (cross i j).obj t) :
    value T X (fromEnd T X z) d τ a = readEnd T X z d a := by
  let A := M T X (atStage X d i)
  have h : sampled T X (fromEnd T X z) d (m := t.unop.len) a τ =
      (embed (underlying A)).app t (readEnd T X z d a) := by
    apply Family.ext
    funext x
    apply NatTrans.ext
    funext s w
    exact section_sweep T X d (m := t.unop.len) (l := s.unop.len) a τ w z
  exact (congrArg ((Integration.retract A).app t) h).trans
    (congrFun (NatTrans.congr_app (Integration.embed_retract A) t) (readEnd T X z d a))

theorem fixed : atTime T X (fromEnd T X z) τ = fromEnd T X z := by
  apply Sweep.ext
  intro p d i j t a
  rw [read_time,value_section,read_section]

theorem relative : (sectionMap T X ▷ I) ≫ cylinder T X = hold _ ≫ sectionMap T X := by
  apply NatTrans.ext
  funext t w
  exact fixed T X (n := t.unop.len) w.2.down w.1.down

theorem relative_strict :
    (strictFamily T X ▷ I) ≫ cylinder T X = hold _ ≫ strictFamily T X := by
  apply NatTrans.ext
  funext t w
  exact fixed T X (n := t.unop.len) w.2.down ((BK.forward T X).app t w.1.down)

theorem relative_cone (f : model X ⟶ T) (θ : ⦋n⦌ ⟶ ⦋0⦌) :
    atTime T X ((fiber T X).map θ.op (cone T X f)) τ =
      (fiber T X).map θ.op (cone T X f) := by
  rw [cone,resize_fromEnd,fixed]

end GLCFoundations.FieldStages.Weights.Sweep
