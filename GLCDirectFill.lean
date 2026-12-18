import GLCDirectView
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
variable {J : Type u} {X Y Z : C}
variable {a : (SimplicialNerve C) _⦋n⦌} {b : (SimplicialNerve C) _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}
open Transport (crush crushR short)
variable (D : Finset J ⥤ C) (d : Word J p) (a : (SimplicialNerve C) _⦋n⦌) (W : Grid D a)
abbrev baseArrow (a : (paths (L n i) (L n i')).obj t) : d.obj i.down ⟶ d.obj i'.down :=
  d.map (homOfLE (show i.down ≤ i'.down from L_le.mp (SimplicialThickening.Path.le
    (J := V (n+p+1)) (i := L n i) (j := L n i') (a.obj 0))))

abbrev baseValue (a : (paths (L n i) (L n i')).obj t) :=
  (eHomEquiv SSet ((D).map (baseArrow d a))).app t PUnit.unit

def baseMap (n : ℕ) (i i' : V.{u} p) : paths (L n i) (L n i') ⟶ sHom (atD D d i) (atD D d i') where
  app _ a := baseValue D d a
  naturality _ _ θ := by
    funext a
    exact congrFun ((eHomEquiv SSet ((D).map (baseArrow d a))).naturality θ) PUnit.unit

abbrev obj (j : V.{u} n) := a.obj (pt j)
def lab : V.{u} (n+p+1) → C :=
  casesLR (fun _ => C) (atD D d) (obj a)
theorem labL (i : V.{u} p) : lab D d a (L n i) = atD D d i :=
  casesL (fun _ => C) (atD D d) (obj a) i
theorem labR (j : V.{u} n) : lab D d a (R p j) = obj a j :=
  casesR (fun _ => C) (atD D d) (obj a) j

def mid (i : V.{u} p) (j : V.{u} n) : cross i j ⟶ sHom (atD D d i) (obj a j) :=
  (splitIso i j).hom ≫ (W.atVertex j).run d i

abbrev attach (b : (cross i j).obj t) := (mid D d a W i j).app t b

theorem attach_splice (u : (Right.leg i).obj t) (v : (link j).obj t) :
    attach D d a W (splice u v) = ((W.atVertex j).run d i).app t (u,v) := by
  change ((W.atVertex j).run d i).app t (sides (splice u v)) = _
  rw [sides_splice]

abbrev tailVal (b : (paths (R p j) (R p j')).obj t) := (a.map _ _).app t (short b)
def grid (W : Grid D a) : ∀ x y : V.{u} (n+p+1), paths x y ⟶ sHom (lab D d a x) (lab D d a y) :=
  let P := fun x y : V.{u} (n+p+1) => paths x y ⟶ sHom (lab D d a x) (lab D d a y)
  casesLR (fun x => ∀ y, P x y)
    (fun i => casesLR (P (L n i))
      (fun i' => baseMap D d n i i' ≫ relabel (labL D d a i).symm (labL D d a i').symm)
      (fun j => mid D d a W i j ≫ relabel (labL D d a i).symm (labR D d a j).symm))
    (fun j => casesLR (P (R p j))
      (fun i => noMap i j _)
      (fun j' => Right.push (act (Transport.crush p n)) (crushR j) (crushR j') ≫ a.map (pt j) (pt j') ≫
        relabel (labR D d a j).symm (labR D d a j').symm))

theorem gridL (b : (paths (L n i) (L n i')).obj t) :
    (grid D d a W (L n i) (L n i')).app t b =
      Right.move (labL D d a i).symm (labL D d a i').symm (baseValue D d b) := by
  rw [grid]; dsimp only; rw [casesL,casesL]; rfl

theorem gridR (b : (paths (R p j) (R p j')).obj t) :
    (grid D d a W (R p j) (R p j')).app t b =
      Right.move (labR D d a j).symm (labR D d a j').symm (tailVal a b) := by
  rw [grid]; dsimp only; rw [casesR,casesR]; rfl

theorem gridCross (b : (cross i j).obj t) :
    (grid D d a W (L n i) (R p j)).app t b =
      Right.move (labL D d a i).symm (labR D d a j).symm (attach D d a W b) := by
  rw [grid]; dsimp only; rw [casesL,casesR]; rfl
end GLCFoundations.FieldStages.Weights.Direct
