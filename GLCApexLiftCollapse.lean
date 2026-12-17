import GLCSweepOver

/-! # Crush the first block and precompose with each stage inclusion -/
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

def crush (p n : ℕ) : block p n ⟶ ⦋n⦌ :=
  casesMap (SimplexCategory.const _ _ 0) (𝟙 _) (fun _ _ => Fin.zero_le _)

theorem crushL (i : V.{u} p) : act (crush p n) (L n i) = first n :=
  ULift.ext _ _ (cases_front _ _ _ _)
theorem crushR (j : V.{u} n) : act (crush p n) (R p j) = j :=
  ULift.ext _ _ (cases_back _ _ _ _)

theorem square (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (e : act g (first.{u} m) = first n)
    (z : V.{u} (m+q+1)) :
    act (crush p n) (act (both f g) z) = act g (act (crush q m) z) := by
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := split z
  · rw [moveL,crushL,crushL,e]
  rw [moveR,crushR,crushR]

variable (d : StringOf X p) (a : (ambient k) _⦋n⦌)
  (h : a.obj (pt (first n)) = model X)
  {i i' : V.{u} p} {j j' : V.{u} n}

abbrev short (b : (paths (R p j) (R p j')).obj t) :=
  (push (act (crush p n)) (crushR j) (crushR j')).app t b

abbrev leg (b : (cross i j).obj t) :=
  (push (act (crush p n)) (crushL i) (crushR j)).app t b

theorem leg_prefix (b : (paths (L n i') (L n i)).obj t) (w : (cross i j).obj t) :
    leg (i := i') (Right.join b w) = leg w := by
  unfold leg
  rw [push_join _ _ (crushL i)]
  apply flags_ext
  intro r
  change _ ∪ _ = _
  apply Set.union_eq_right.mpr
  intro z hz
  let e := ((push (act (crush p n)) (crushL i') (crushL i)).app t b).obj r
  have ez := le_antisymm (e.le_right z hz) (e.left_le z hz)
  rw [ez]
  exact ((leg w).obj r).left

def attach (h : a.obj (pt (first n)) = model X) (b : (cross i j).obj t) :=
  (sHomComp (stage X d i) (model X) (a.obj (pt j))).app t
    ((eHomEquiv SSet (Mapping.inc X (atStage X d i))).app t PUnit.unit,
      Right.move h rfl ((a.map _ _).app t (leg b)))

theorem attach_prefix (b : (paths (L n i') (L n i)).obj t) (w : (cross i j).obj t) :
    attach X d a h (Right.join b w) = (sHomComp (stage X d i') (stage X d i) (a.obj (pt j))).app t
      (baseValue X d b,attach X d a h w) := by
  unfold attach
  rw [leg_prefix,← show (stages X).map (arrow X d b) ≫ Mapping.inc X (atStage X d i) =
    Mapping.inc X (atStage X d i') from (splitCocone X).w _,strictComp]
  exact congrFun (NatTrans.congr_app (e_assoc SSet (stage X d i') (stage X d i)
    (model X) (a.obj (pt j))) t) (_,_,_)

end GLCFoundations.FieldStages.Weights.Transport
