import GLCSpanHornFaces
import GLCSpanJoin

/-!
# Inner lifts for a leading vertex

The décalage D X adds a free leading vertex to every simplex.
Deleting this vertex lifts inner horns. For the join with
an edge, prescribe both vertex faces before lifting the relative cell.
-/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Span.Under
open Right
variable {n m : ℕ} {X Y : SSet.{u}} {i : Fin (n+3)}

def D (X : SSet.{u}) : SSet.{u} where
  obj t := X _⦋t.unop.len+1⦌
  map θ := X.map (shift (arr θ.unop)).op
  map_id t := by
    change X.map (shift (𝟙 ⦋t.unop.len⦌)).op = _
    rw [shift_id,op_id,CategoryTheory.Functor.map_id]
  map_comp {r s t} θ ψ := by
    change X.map (shift (arr ψ.unop ≫ arr θ.unop)).op = _
    rw [shift_comp,op_comp,Functor.map_comp]

def Dmap (p : X ⟶ Y) : D X ⟶ D Y where
  app t := p.app (op ⦋t.unop.len+1⦌)
  naturality _ _ θ := p.naturality (shift (arr θ.unop)).op

theorem shift_face (j : Fin (n+2)) : shift (SimplexCategory.δ j) = SimplexCategory.δ j.succ := by
  ext x : 3
  induction x using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero j).symm
  | succ x => exact (Fin.succ_succAbove_succ j x).symm

theorem D_face (j : Fin (n+2)) (a : (D X) _⦋n+1⦌) :
    (D X).δ j a = X.δ j.succ a := by
  change X.map (shift (SimplexCategory.δ j)).op a = _
  rw [shift_face]
  rfl

theorem drop_shift (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    SimplexCategory.δ 0 ≫ shift θ = θ ≫ SimplexCategory.δ 0 := by
  ext x : 3
  rfl

def drop (X : SSet.{u}) : D X ⟶ X where
  app _ := X.δ 0
  naturality r s θ := by
    change X.map (shift (arr θ.unop)).op ≫ X.map (SimplexCategory.δ 0).op =
      X.map (SimplexCategory.δ 0).op ≫ X.map (arr θ.unop).op
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,drop_shift]

def InnerLift (p : X ⟶ Y) : Prop :=
  ∀ {n : ℕ} {i : Fin (n+3)}, 0 < i → i < Fin.last (n+2) →
    ∀ (w : Fan X i) (y : Y _⦋n+2⦌), (w.map p).Matches y →
      ∃ x, w.Matches x ∧ p.app _ x = y

namespace Fan
variable (w : Fan (D X) i) (y : X _⦋n+2⦌)

def lead : ∀ j : Fin (n+4), j ≠ i.succ → X _⦋n+2⦌ :=
  Fin.cases (fun _ => y) (fun j h => w.face j (fun e => h (congrArg Fin.succ e)))

/-- The join of the parameter horn with one vertex, relative to its
opposite face. The omitted index becomes i+1. -/
def prepend (h : (w.map (drop X)).Matches y) : Fan X i.succ where
  face := w.lead y
  overlap a b e ha hb := by
    induction a using Fin.cases with
    | zero =>
      exact (h b (fun u => hb (congrArg Fin.succ u))).symm
    | succ a =>
      induction b using Fin.cases with
      | zero => exact (not_le_of_gt (Fin.succ_pos a) e).elim
      | succ b =>
        have u : a.castSucc ≠ i := fun r => ha (congrArg Fin.succ r)
        have v : b.succ ≠ i := fun r => hb (congrArg Fin.succ r)
        have g := w.overlap a b (Fin.succ_le_succ_iff.mp e) u v
        rw [D_face,D_face] at g
        exact g

theorem prepend_matches (h : (w.map (drop X)).Matches y) (x : X _⦋n+3⦌) :
    (w.prepend y h).Matches x ↔ w.Matches x ∧ X.δ 0 x = y := by
  constructor
  · intro e
    refine ⟨fun j hj => ?_,e 0 (Fin.succ_ne_zero _).symm⟩
    rw [D_face]
    exact e j.succ (fun a => hj (Fin.succ_injective _ a))
  rintro ⟨e,k⟩ j hj
  induction j using Fin.cases with
  | zero => exact k
  | succ j =>
    have g := e j (fun a => hj (congrArg Fin.succ a))
    rw [D_face] at g
    exact g

end Fan

theorem drop_lift (X : SSet.{u}) [SSet.Quasicategory X] : InnerLift (drop X) := by
  intro n i _ hn w y h
  obtain ⟨x,hx⟩ := (w.prepend y h).fill (Fin.succ_pos i) (Fin.succ_lt_succ_iff.mpr hn)
  exact ⟨x,(w.prepend_matches y h x).mp hx⟩

/-- Relative edge cell. The prescribed vertex joins are a and b.
Face zero removes the first vertex and face one removes the second.
Their common tail must agree. The parameter horn now omits i+2. -/
theorem join_edge [SSet.Quasicategory X] (hn : i < Fin.last (n+2))
    (w : Fan (D (D X)) i) (a b : (D X) _⦋n+2⦌)
    (ha : (w.map (Dmap (drop X))).Matches a) (hb : (w.map (drop (D X))).Matches b)
    (h : X.δ 0 a = X.δ 0 b) :
    ∃ t : X _⦋n+4⦌, w.Matches t ∧ X.δ 0 t = a ∧ X.δ 1 t = b := by
  let v := w.prepend b hb
  have hv : (v.map (drop X)).Matches a := by
    intro j hj
    induction j using Fin.cases with
    | zero => exact h
    | succ j =>
      have e := ha j (fun q => hj (congrArg Fin.succ q))
      rw [D_face] at e
      exact e
  obtain ⟨t,ht⟩ := (v.prepend a hv).fill (Fin.succ_pos i.succ)
    (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hn))
  obtain ⟨u,r⟩ := (v.prepend_matches a hv t).mp ht
  obtain ⟨k,s⟩ := (w.prepend_matches b hb t).mp u
  exact ⟨t,k,r,(D_face 0 t).symm.trans s⟩

/-- Fill the remaining vertex join over the given common tail,
then apply the relative edge cell. -/
theorem lift_wing [SSet.Quasicategory X] (h₀ : 0 < i) (hn : i < Fin.last (n+2))
    (w : Fan (D (D X)) i) (b : (D X) _⦋n+2⦌)
    (hb : (w.map (drop (D X))).Matches b) :
    ∃ t, w.Matches t ∧ (drop (D X)).app _ t = b := by
  have e : ((w.map (Dmap (drop X))).map (drop X)).Matches (X.δ 0 b) := by
    intro j hj
    have k := hb j hj
    refine (congrFun ((drop X).naturality (SimplexCategory.δ j).op) b).symm.trans ?_
    refine (congrArg (X.δ 0) k).trans ?_
    change X.δ 0 ((D X).δ 0 (w.face j hj)) = X.δ 0 (X.δ 0 (w.face j hj))
    rw [D_face]
    exact congrFun (X.δ_comp_δ (i := (0 : Fin (n+3))) le_rfl) (w.face j hj)
  obtain ⟨a,ha,r⟩ := drop_lift X h₀ hn _ _ e
  obtain ⟨t,ht,_,s⟩ := join_edge hn w a b ha hb r
  exact ⟨t,ht,(D_face 0 t).trans s⟩

end GLCFoundations.CoherentNerve.Span.Under
