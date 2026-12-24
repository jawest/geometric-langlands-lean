import GLCAmitsurBarVerticalCells

/-! The missing degree −3 contribution, including normalized supports. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarVertical
open GLCAmitsurBarPrism GLCAmitsurBarObstruction GLCAmitsurBarClass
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


variable (t : Ternary (A := A) (B := B) (tensorActions B X) (tensorActions B Y) x)

def triplesAt (m n : ℕ) : Three B (X.X m) Y n :=
  fun i _ _ _ a b c => gen B X i m ≫ (t.fill a b c).hom m n

def pairPart (e : B →ₐ[A] A) : Pairs D E :=
  fun _ _ _ a b m n => prolong (B := B) X Y (a ≫ b) m n (kThree e (triplesAt x t m n) a b)

theorem pair_support (a : i ⟶ j) (b : j ⟶ k) :
    Supported (-1-2) (pairPart x t e i j k a b) := by
  intro m n h
  have hz : ∀ {i j k l} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l), (t.fill a b c).hom m n = 0 :=
    fun a b c => (t.fill a b c).zero _ _ (by omega)
  simp [pairPart,kThree,triplesAt,hz,prolong_zero]

theorem pair_left (a : i ⟶ j) : pairPart x t e i i j (𝟙 i) a = 0 := by
  funext m n
  unfold pairPart kThree
  rw [shift_id]
  simp [triplesAt,t.first,t.mid,prolong_zero]

theorem pair_right (a : i ⟶ j) : pairPart x t e i j j a (𝟙 j) = 0 := by
  funext m n
  unfold pairPart kThree
  rw [shift_id]
  simp [triplesAt,t.mid,t.last,prolong_zero]

def totalCorrection (t : Ternary (A := A) (B := B) (tensorActions B X) (tensorActions B Y) x) (e : B →ₐ[A] A) : layer U V (-1) :=
  ⟨⟨(objPart x e, arrowPart x e, pairPart x t e), by
    refine ⟨obj_support x e, fun _ _ a => arrow_support x e a, fun _ _ _ a b =>
      pair_support e x t a b, arrow_unit x e, fun _ _ a => pair_left e x t a,
      fun _ _ a => pair_right e x t a⟩⟩, by
    have h : (correction x e).val.val ∈ compatible U V := (correction x e).property
    exact ⟨h.1,h.2.1,fun i j k a b => prolong_along (a ≫ b)
      (fun m n => kThree e (triplesAt x t m n) a b)⟩⟩

theorem d_pair (a : i ⟶ j) (b : j ⟶ k) (m n : ℕ) :
    gen B X i m ≫ vertical true (pairPart x t e i j k a b) m n =
      kThree e (nextTwo (pairsAt x m n)) a b := by
  have h : pre (unitAt B X i) (pairPart x t e i j k a b) =
      post (dropAt e Y k)
        (pre (unitAt B X ⦋0⦌) (t.fill (head i) (shift a) (shift b)).hom -
         pre (unitAt B X i) (t.fill (tail i) (shift a) (shift b)).hom +
         pre (unitAt B X i) (t.fill a (tail j) (shift b)).hom -
         pre (unitAt B X i) (t.fill a b (tail k)).hom) := by
    funext p q
    exact prolong_gen (a ≫ b) (kThree e (triplesAt x t p q) a b)
  have w := congrArg (vertical true) h
  rw [vert_pre, vert_post, map_sub (vertical true), map_add (vertical true), map_sub (vertical true), vert_pre, vert_pre, vert_pre, vert_pre] at w
  have z := congrFun (congrFun w m) n
  simp only [post, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.sub_apply, on_ternary] at z
  exact z

end
end GLCAmitsurBarVertical
