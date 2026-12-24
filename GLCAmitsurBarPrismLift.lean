import GLCAmitsurBarPrismTensor
import GLCAmitsurBarPrismRows
import GLCAmitsurBarObstructionLift

/-! Lift the row contractions back to an actual normalized semilinear
total cochain of degree −1. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarPrism
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k l : SimplexCategory}

variable {X Y : Complex A}
local notation "U" => tensorActions B X
local notation "V" => tensorActions B Y
local notation "D" => diagramOf B X
local notation "E" => diagramOf B Y
variable (e : B →ₐ[A] A) (x : Family (A := A) (diagramOf B X) (diagramOf B Y))

def arrowsAt (m n : ℕ) : One B (X.X m) Y n :=
  fun (i j : SimplexCategory) (a : i ⟶ j) => gen B X i m ≫ (x.squares.path a).hom m n

def pairsAt (m n : ℕ) : Two B (X.X m) Y n :=
  fun (i j k : SimplexCategory) (a : i ⟶ j) (b : j ⟶ k) => gen B X i m ≫ (x.binary.face a b).hom m n

def objPart (e : B →ₐ[A] A) : Objects D E :=
  fun i m n => prolong (B := B) X Y (𝟙 i) m n (kOne e (arrowsAt (B := B) (X := X) (Y := Y) x m n) i)

def arrowPart (e : B →ₐ[A] A) : Arrows D E :=
  fun _ _ a m n => prolong (B := B) X Y a m n (-kTwo e (pairsAt (B := B) (X := X) (Y := Y) x m n) a)

theorem obj_support (e : B →ₐ[A] A) (i : SimplexCategory) : Supported (-1) (objPart (X := X) (Y := Y) x e i) := by
  intro m n h
  have hz : ∀ {i j} (a : i ⟶ j), (x.squares.path a).hom m n = 0 :=
    fun a => (x.squares.path a).zero _ _ (show n+1 ≠ m by omega)
  simp [objPart, kOne, arrowsAt, hz, prolong_zero]

theorem arrow_support (e : B →ₐ[A] A) (a : i ⟶ j) :
    Supported (-1-1) (arrowPart (X := X) (Y := Y) x e i j a) := by
  intro m n h
  have hz : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k), (x.binary.face a b).hom m n = 0 :=
    fun a b => (x.binary.face a b).zero _ _ (by omega)
  simp [arrowPart, kTwo, pairsAt, hz, prolong_zero]

theorem arrow_unit (e : B →ₐ[A] A) (i : SimplexCategory) : arrowPart (X := X) (Y := Y) x e i i (𝟙 i) = 0 := by
  funext m n
  have h := kTwo_unit e (pairsAt (B := B) (X := X) (Y := Y) x m n) (by intros; simp [pairsAt, x.left])
    (by intros; simp [pairsAt, x.right]) i
  unfold arrowPart
  rw [h, neg_zero, prolong_zero]
  rfl

def correction (e : B →ₐ[A] A) : layer U V (-1) :=
  ⟨⟨(objPart (X := X) (Y := Y) x e, arrowPart (X := X) (Y := Y) x e, 0), by
    refine ⟨obj_support x e, fun _ _ a => arrow_support x e a, ?_, arrow_unit x e,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    intro i j k a b m n h; rfl⟩, by
    refine ⟨fun i => prolong_along (𝟙 i) (fun m n => kOne e (arrowsAt (B := B) (X := X) (Y := Y) x m n) i),
      fun i j a => prolong_along a (fun m n => -kTwo e (pairsAt (B := B) (X := X) (Y := Y) x m n) a),
      fun _ _ _ _ _ => Submodule.zero_mem _⟩⟩

theorem one_read (m n : ℕ) (h : ClosedOne (arrowsAt (B := B) (X := X) (Y := Y) x m n)) (a : i ⟶ j) :
    gen B X i m ≫ hZero D E (objPart (X := X) (Y := Y) x e) i j a m n =
    gen B X i m ≫ (x.squares.path a).hom m n := by
  change gen B X i m ≫ (((D).map a).f m ≫ objPart (X := X) (Y := Y) x e j m n -
    objPart (X := X) (Y := Y) x e i m n ≫ ((E).map a).f n) = _
  rw [Preadditive.comp_sub, ← Category.assoc, gen_op, ← Category.assoc]
  unfold objPart
  rw [prolong_gen, prolong_gen]
  exact contract_one e _ h a

theorem two_read (m n : ℕ) (h : ClosedTwo (pairsAt (B := B) (X := X) (Y := Y) x m n)) (a : i ⟶ j) (b : j ⟶ k) :
    gen B X i m ≫ (-hOne D E (arrowPart (X := X) (Y := Y) x e) i j k a b m n) =
    gen B X i m ≫ (x.binary.face a b).hom m n := by
  change gen B X i m ≫ (-(((D).map a).f m ≫ arrowPart (X := X) (Y := Y) x e j k b m n -
    arrowPart (X := X) (Y := Y) x e i k (a ≫ b) m n + arrowPart (X := X) (Y := Y) x e i j a m n ≫ ((E).map b).f n)) = _
  rw [Preadditive.comp_neg, Preadditive.comp_add, Preadditive.comp_sub,
    ← Category.assoc, gen_op, ← Category.assoc]
  unfold arrowPart
  rw [prolong_gen, prolong_gen, prolong_gen, Preadditive.neg_comp]
  change _ = pairsAt (B := B) (X := X) (Y := Y) x m n i j k a b
  rw [← contract_two e _ h a b]
  abel

end
end GLCAmitsurBarPrism
