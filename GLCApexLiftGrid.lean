import GLCApexLiftCollapse

/-! # Enriched maps for a stage string followed by a variable apex simplex -/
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

abbrev obj (j : V.{u} n) := a.obj (pt j)
def lab : V.{u} (n+p+1) → Ch k :=
  casesLR (fun _ => Ch k) (stage X d) (obj a)
theorem labL (i : V.{u} p) : lab X d a (L n i) = stage X d i :=
  casesL (fun _ => Ch k) (stage X d) (obj a) i
theorem labR (j : V.{u} n) : lab X d a (R p j) = obj a j :=
  casesR (fun _ => Ch k) (stage X d) (obj a) j

def mid (h : obj a (first n) = model X) (i : V.{u} p) (j : V.{u} n) :
    cross i j ⟶ sHom (stage X d i) (obj a j) :=
  (ChosenFiniteProducts.lift (ChosenFiniteProducts.toUnit _ ≫
      eHomEquiv SSet (Mapping.inc X (atStage X d i)))
    (push (act (crush p n)) (crushL i) (crushR j) ≫ a.map _ _ ≫ relabel h rfl)) ≫
    sHomComp (stage X d i) (model X) (obj a j)

abbrev tailVal (b : (paths (R p j) (R p j')).obj t) := (a.map _ _).app t (short b)
def grid (h : obj a (first n) = model X) : ∀ x y : V.{u} (n+p+1), paths x y ⟶ sHom (lab X d a x) (lab X d a y) :=
  let P := fun x y : V.{u} (n+p+1) => paths x y ⟶ sHom (lab X d a x) (lab X d a y)
  casesLR (fun x => ∀ y, P x y)
    (fun i => casesLR (P (L n i))
      (fun i' => baseMap X d n i i' ≫ relabel (labL X d a i).symm (labL X d a i').symm)
      (fun j => mid X d a h i j ≫ relabel (labL X d a i).symm (labR X d a j).symm))
    (fun j => casesLR (P (R p j))
      (fun i => noMap i j _)
      (fun j' => push (act (crush p n)) (crushR j) (crushR j') ≫ a.map (pt j) (pt j') ≫
        relabel (labR X d a j).symm (labR X d a j').symm))

theorem gridL (b : (paths (L n i) (L n i')).obj t) :
    (grid X d a h (L n i) (L n i')).app t b =
      Right.move (labL X d a i).symm (labL X d a i').symm (baseValue X d b) := by
  rw [grid]; dsimp only; rw [casesL,casesL]; rfl

theorem gridR (b : (paths (R p j) (R p j')).obj t) :
    (grid X d a h (R p j) (R p j')).app t b =
      Right.move (labR X d a j).symm (labR X d a j').symm (tailVal a b) := by
  rw [grid]; dsimp only; rw [casesR,casesR]; rfl

theorem gridCross (b : (cross i j).obj t) :
    (grid X d a h (L n i) (R p j)).app t b =
      Right.move (labL X d a i).symm (labR X d a j).symm (attach X d a h b) := by
  rw [grid]; dsimp only; rw [casesL,casesR]; rfl


end GLCFoundations.FieldStages.Weights.Transport
