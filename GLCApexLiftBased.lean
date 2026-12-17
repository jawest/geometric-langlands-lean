import GLCApexLiftCenter

/-! # Choose a contraction with the prescribed apex at its center -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
open Span.Under (Malcev pathFiber pairPath pathMap baseMap pairPath_base pairPath_run path_ext)
open ConeTrack (rightIso rightDeformation intoRight fromRight intoRight_fromRight)

variable (v : (fiber T X) _⦋0⦌)

theorem prescribed :
    ∃ z : (actual T X v) _⦋0⦌, (projection T X v).app _ z =
      (ins T X).app _ (vertex T X v) := by
  obtain ⟨a,l,r⟩ := lift_back T X v
  have e : (full X).map (Right.initial 0).op a.val = (full X).map (down 0).op (root X) := by
    rw [Lifting.initial_face]
    refine Eq.trans ?_ (point_zero (root X)).symm
    exact (source_zero _).symm.trans a.property
  have g : (full X).map (tip 0).op a.val = v.val := by
    rw [show tip 0 = SimplexCategory.δ 0 from by ext i : 3;fin_cases i;rfl]; exact l
  refine ⟨⟨a.val,e,g⟩,Subtype.ext ?_⟩
  refine (congrArg Subtype.val r).trans ?_
  exact (congrArg (fun z : (LMap T X) _⦋0⦌ => z.val.val) (turn_ins T X (vertex T X v))).symm

def center := (prescribed T X v).choose

abbrev central := constant (actual T X v) (center T X v)
def collapse : Fin 2 → (actual T X v ⟶ actual T X v) :=
  Fin.cases (central T X v) (fun _ => 𝟙 _)

theorem timed :
    ∃ H : actual T X v ⊗ I ⟶ actual T X v,
      endpoint _ 0 ≫ H = central T X v ∧ endpoint _ 1 ≫ H = 𝟙 _ := by
  have e := right_out (covers_out (every X)) v.val
  obtain ⟨H,_,h⟩ := e.cylinder (ChosenFiniteProducts.toUnit _) (collapse T X v)
    (fun _ => rfl)
  exact ⟨H,h 0,h 1⟩

def track := (timed T X v).choose

theorem center_image : central T X v ≫ projection T X v ≫ outMap T X =
    Span.Under.fixed v _ ≫ retract T X := by
  apply NatTrans.ext
  funext t x
  have e : (outMap T X).app _ ((projection T X v).app _ (center T X v)) =
      (retract T X).app _ v := by
    rw [center,(prescribed T X v).choose_spec]
    exact congrArg ((strictFamily T X).app _) (ConeTrack.intoRight_apply k (model X) T 0 _)
  exact (point_map (projection T X v ≫ outMap T X) (center T X v) t).trans
    ((congrArg (fun z => Cylinder.point z t) e).trans (point_map (retract T X) v t).symm)

end GLCFoundations.FieldStages.Weights.Transport
