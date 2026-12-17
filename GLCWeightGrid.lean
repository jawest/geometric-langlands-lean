import GLCWeightBlocks

/-! # The three types of maps of the assembled coherent simplex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q : ℕ}
variable (z : (BK.total T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}


abbrev stage (i : V.{u} p) := (stages X).obj (atStage X d i)

def label (n : ℕ) : V.{u} (n+p+1) → Ch k :=
  casesLR (fun _ => Ch k) (stage X d) (fun _ => T)

theorem labelL (i : V.{u} p) : label T X d n (L n i) = stage X d i :=
  casesL (fun _ => Ch k) (stage X d) (fun _ => T) i

theorem labelR (j : V.{u} n) : label T X d n (R p j) = T :=
  casesR (fun _ => Ch k) (stage X d) (fun _ => T) j

abbrev arrow (a : (paths (L n i) (L n i')).obj t) : atStage X d i ⟶ atStage X d i' :=
  d.map (homOfLE (show i.down ≤ i'.down from L_le.mp (SimplicialThickening.Path.le
    (J := V (n+p+1)) (i := L n i) (j := L n i') (a.obj 0))))

abbrev baseValue (a : (paths (L n i) (L n i')).obj t) :=
  (eHomEquiv SSet ((stages X).map (arrow X d a))).app t PUnit.unit

def baseMap (n : ℕ) (i i' : V.{u} p) : paths (L n i) (L n i') ⟶ sHom (stage X d i) (stage X d i') where
  app _ a := baseValue X d a
  naturality _ _ θ := by
    funext a
    exact congrFun ((eHomEquiv SSet ((stages X).map (arrow X d a))).naturality θ) PUnit.unit

def crossMap (i : V.{u} p) (j : V.{u} n) : cross i j ⟶ sHom (stage X d i) T where
  app _ a := readEnd T X z d a
  naturality _ _ θ := by funext a; exact readEnd_map T X z d a θ

def noMap (i : V.{u} p) (j : V.{u} n) (S : SSet.{u}) : paths (R p j) (L n i) ⟶ S where
  app _ a := (not_le_of_gt (sep i j) (SimplicialThickening.Path.le (a.obj 0))).elim
  naturality _ _ _ := by
    funext a
    exact (not_le_of_gt (sep i j) (SimplicialThickening.Path.le (a.obj 0))).elim

def grid : ∀ x y : V.{u} (n+p+1), paths x y ⟶ sHom (label T X d n x) (label T X d n y) :=
  let P := fun x y : V.{u} (n+p+1) => paths x y ⟶ sHom (label T X d n x) (label T X d n y)
  casesLR (fun x => ∀ y, P x y)
    (fun i => casesLR (P (L n i))
      (fun i' => baseMap X d n i i' ≫ relabel (labelL T X d i).symm (labelL T X d i').symm)
      (fun j => crossMap T X z d i j ≫ relabel (labelL T X d i).symm (labelR T X d j).symm))
    (fun j => casesLR (P (R p j))
      (fun i => noMap i j _)
      (fun j' => ChosenFiniteProducts.toUnit _ ≫ eId SSet T ≫
        relabel (labelR T X d j).symm (labelR T X d j').symm))

theorem gridL (a : (paths (L n i) (L n i')).obj t) :
    (grid T X z d (L n i) (L n i')).app t a =
      move (labelL T X d i).symm (labelL T X d i').symm (baseValue X d a) := by
  rw [grid]; dsimp only; rw [casesL,casesL]; rfl

theorem gridR (a : (paths (R p j) (R p j')).obj t) :
    (grid T X z d (R p j) (R p j')).app t a =
      move (labelR T X d j).symm (labelR T X d j').symm (unit T t) := by
  rw [grid]; dsimp only; rw [casesR,casesR]; rfl

theorem gridCross (a : (cross i j).obj t) :
    (grid T X z d (L n i) (R p j)).app t a =
      move (labelL T X d i).symm (labelR T X d j).symm (readEnd T X z d a) := by
  rw [grid]; dsimp only; rw [casesL,casesR]; rfl

end GLCFoundations.FieldStages.Weights
