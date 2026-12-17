import GLCApexLiftGrid

/-! # Preservation of enriched composition in both terminal cases -/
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
variable (d : StringOf X p) (a : (ambient k) _⦋n⦌)
  (h : a.obj (pt (first n)) = model X)
  {i i' : V.{u} p} {j j' : V.{u} n}

theorem tail_join {j'' : V.{u} n} (b : (paths (R p j) (R p j')).obj t)
    (w : (paths (R p j') (R p j'')).obj t) :
    tailVal a (Right.join b w) = (sHomComp (obj a j) (obj a j') (obj a j'')).app t
      (tailVal a b,tailVal a w) := by
  unfold tailVal short
  erw [push_join _ _ (crushR j')]
  exact congrFun (NatTrans.congr_app (a.map_comp _ _ _) t) (short b,short w)

theorem suffix (b : (cross i j).obj t) (w : (paths (R p j) (R p j')).obj t) :
    attach X d a h (Right.join b w) = (sHomComp (stage X d i) (obj a j) (obj a j')).app t
      (attach X d a h b,tailVal a w) := by
  have e : (a.map _ _).app t (leg (Right.join b w)) =
      (sHomComp (obj a (first n)) (obj a j) (obj a j')).app t
        ((a.map _ _).app t (leg b),tailVal a w) := by
    unfold leg
    erw [push_join _ _ (crushR j)]
    exact congrFun (NatTrans.congr_app (a.map_comp _ _ _) t) (leg b,short w)
  unfold attach
  erw [e,move_comp h (rfl : obj a j = _) rfl]
  exact (congrFun (NatTrans.congr_app (e_assoc SSet (stage X d i) (model X)
    (obj a j) (obj a j')) t) ((eHomEquiv SSet (Mapping.inc X (atStage X d i))).app t PUnit.unit,
      Right.move h rfl ((a.map _ _).app t (leg b)), tailVal a w)).symm

end GLCFoundations.FieldStages.Weights.Transport
