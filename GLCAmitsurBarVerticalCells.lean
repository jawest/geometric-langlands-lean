import GLCAmitsurBarVerticalObject

/-! Vertical derivatives of the actual chosen binary and ternary cells. -/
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

theorem binary_d (a : i ⟶ j) (b : j ⟶ k) :
    vertical false (x.binary.face a b).hom = hOne D E (coordinates x).2.1 i j k a b := by
  funext m n
  by_cases w : n+1=m
  · subst m
    have h := (x.binary.face a b).comm n
    rw [GLCAmitsurNaturalityCell.paste_hom, add_sub_right_comm] at h
    rw [sub_eq_add_neg (_ ≫ ((E).obj k).d _ _)] at h
    exact h.symm
  · have h : Supported (-2) (x.binary.face a b).hom :=
      fun _ _ hw => (x.binary.face a b).zero _ _ (by omega)
    have hz : ∀ {i j} (a : i ⟶ j), (x.squares.path a).hom m n = 0 :=
      fun a => (x.squares.path a).zero m n w
    rw [vert_support false h m n (by omega)]
    simp [hOne, coordinates, pre, post, hz]

theorem ternary_d (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) :
    vertical true (t.fill a b c).hom = defect x.binary a b c := by
  funext m n
  by_cases w : n+2=m
  · subst m; exact ((t.fill a b c).comm n).symm
  have h : Supported (-3) (t.fill a b c).hom :=
    fun _ _ hw => (t.fill a b c).zero _ _ (by omega)
  have hz : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k), (x.binary.face a b).hom m n = 0 :=
    fun a b => (x.binary.face a b).zero _ _ w
  rw [vert_support true h m n (by omega)]
  simp [defect,hz]

theorem on_binary (a : i ⟶ j) (b : j ⟶ k) (m n : ℕ) :
    pre (unitAt B X i) (vertical false (x.binary.face a b).hom) m n =
      nextOne (arrowsAt x m n) i j k a b := by
  rw [binary_d]
  change gen B X i m ≫ (((D).map a).f m ≫ (x.squares.path b).hom m n -
    (x.squares.path (a ≫ b)).hom m n + (x.squares.path a).hom m n ≫ ((E).map b).f n) = _
  rw [Preadditive.comp_add, Preadditive.comp_sub, ← Category.assoc, gen_op]
  unfold nextOne arrowsAt op
  rw [Category.assoc]

theorem on_ternary (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) (m n : ℕ) :
    pre (unitAt B X i) (vertical true (t.fill a b c).hom) m n =
      nextTwo (pairsAt x m n) i j k l a b c := by
  rw [ternary_d]
  change gen B X i m ≫ defect x.binary a b c m n = _
  unfold defect
  rw [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.comp_sub,
    ← Category.assoc, gen_op]
  unfold nextTwo pairsAt op
  rw [Category.assoc (gen B X i m) _ (((E).map c).f n)]

theorem d_arrow (a : i ⟶ j) (m n : ℕ) :
    gen B X i m ≫ vertical false (arrowPart x e i j a) m n =
      -kTwo e (nextOne (arrowsAt x m n)) a := by
  have h : pre (unitAt B X i) (arrowPart x e i j a) =
      -post (dropAt e Y j)
        (pre (unitAt B X ⦋0⦌) (x.binary.face (head i) (shift a)).hom -
         pre (unitAt B X i) (x.binary.face (tail i) (shift a)).hom +
         pre (unitAt B X i) (x.binary.face a (tail j)).hom) := by
    funext p q
    exact prolong_gen a (-(kTwo e (pairsAt x p q) a))
  have w := congrArg (vertical false) h
  rw [vert_pre, map_neg, vert_post, map_add, map_sub, vert_pre, vert_pre, vert_pre] at w
  have z := congrFun (congrFun w m) n
  simp only [Pi.neg_apply, post, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.sub_apply, on_binary] at z
  exact z

end
end GLCAmitsurBarVertical
