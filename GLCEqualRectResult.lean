import GLCEqualRectApex
import GLCEqualRectRecover
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open PairRect (K generator atTime strictPair)
local notation "N" => LinearPost.nerve k

theorem ends_of_triple (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (diagram N 1).app (op ⦋1⦌) (triple f g h) = edge f ∧
    (apex N 1).app (op ⦋1⦌) (triple f g h) = edge h := by
  obtain ⟨a,_,v⟩ := triple_faces f g h
  constructor
  · change (N).map (front 1 1).op _ = _
    rw [show front 1 1 = SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)
      from by ext i : 3; fin_cases i <;> rfl,op_comp,FunctorToTypes.map_comp_apply]
    exact (congrArg ((N).δ 2) v).trans (triangle_faces _ _).1
  change (N).map (Cocones.back 1 1).op _ = _
  rw [show Cocones.back 1 1 = SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)
    from by ext i : 3;fin_cases i <;> rfl,op_comp,FunctorToTypes.map_comp_apply]
  exact (congrArg ((N).δ 0) a).trans (triangle_faces _ _).2.1

theorem strict_base {T : Bool → N _⦋3⦌} (p : Steps T) {R : Shape N} (e : read R = p.bottom) :
    R ≫ diagram N 1 = strictPair (p.j false) (p.j true) ∧
      (complete R).tip = edge p.h := by
  constructor
  · apply PairRect.detect
    intro b
    refine (congrArg ((diagram N 1).app (op ⦋1⦌)) (congrFun e b)).trans ?_
    refine (ends_of_triple (p.j b) p.cofork.π p.h).1.trans ?_
    rw [PairRect.strictPair_edge]
    cases b <;> rfl
  exact (congrArg ((apex N 1).app (op ⦋1⦌)) (congrFun e false)).trans
    (ends_of_triple (p.j false) p.cofork.π p.h).2

/-- A coherent edge of cocones on the walking pair is the mixed
part of K ⋆ Δ[1]. Its tail is C→D. Keep D while replacing both the
parallel pair and C. The new C is the vertex of an ordinary cofork
and carries the separate arrow p.h to D. -/
theorem rectify {d : K.{u+1} ⟶ LinearPost.nerve k} (c : ConeData d 1) :
    ∃ (p : Steps (read c.cells)) (F : K ⟶ mixed N 2) (H : K ⊗ Δ[1] ⟶ mixed N 1),
      F ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = c.cells ∧
      atTime _ 1 ≫ H = F ≫ reindex N (SimplexCategory.δ (1 : Fin 3)) ∧
      read (atTime _ 0 ≫ H) = p.bottom ∧
      (atTime _ 0 ≫ H) ≫ diagram N 1 = strictPair (p.j false) (p.j true) ∧
      H ≫ apex N 1 = Cocones.fixed _ (edge p.h) ∧
      (N).δ 0 c.tip = vertex p.D ∧
      (∀ b, F.app _ (generator b) = p.target b) ∧
      ∀ b, (PairRect.leg b ▷ (Δ[1] : SSet.{u+1})) ≫ H =
        foldPanel (S:=mixed N 1) p.source b := by
  obtain ⟨p⟩ := assemble _ (shared c.cells)
  obtain ⟨F,H,a,b,e,ff,hh⟩ := p.comparisons
  obtain ⟨r,t⟩ := strict_base p e
  have v : H ≫ apex N 1 = Cocones.fixed _ (edge p.h) := by
    rw [apex_fixed,← t]
    apply congrArg
    exact congrFun (NatTrans.congr_app (apex_fixed H).symm _) ((atTime _ 0).app _ (generator false))
  refine ⟨p,F,H,a,b,e,r,v,?_,ff,hh⟩
  have x : (N).δ 0 (complete F).tip = c.tip :=
    (drop_tip F 0).symm.trans (by rw [a]; exact tip_eq c)
  have y : (N).δ 1 (complete F).tip = edge p.h := by
    rw [← drop_tip,← b]
    exact congrFun (NatTrans.congr_app v _) ((atTime _ 1).app _ (generator false))
  erw [← x,← (N).δ_comp_δ_apply (i:=0) (j:=0) (by decide) (complete F).tip,y]
  exact simplicialNerveVertices.injective rfl

end GLCFoundations.EqualRect
