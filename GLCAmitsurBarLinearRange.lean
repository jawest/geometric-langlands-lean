import GLCAmitsurBarLinearPrism

/-! An explicit total homotopy from any ternary-compatible family to
its vertex evaluation. Its object, arrow and pair coordinates use the
three linear prism operators with signs +, −, +. No vertical vanishing
is required. Only restriction through the three-skeleton is asserted. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarLinear
open GLCAmitsurBarVertical
open GLCAmitsurBarPrism GLCAmitsurBarObstruction GLCAmitsurBarClass
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k l : SimplexCategory}


variable {X Y : Complex A}
local notation "U" => tensorActions B X
local notation "V" => tensorActions B Y
local notation "D" => diagramOf B X
local notation "E" => diagramOf B Y
variable (ε : B →ₗ[A] A) (x : Family (A := A) (diagramOf B X) (diagramOf B Y))
variable (hε : ε 1 = 1)

def baseMap : X ⟶ Y := enter B X ≫ x.app ⦋0⦌ ≫ leaveLin ε Y

abbrev objectsLin : Objects D E := (primitive ε x).val.val.1
abbrev arrowsLin : Arrows D E := (primitive ε x).val.val.2.1

include hε in
theorem object_d (i : SimplexCategory) (m : ℕ) :
    gen B X i m ≫ vertical true (objectsLin ε x i) m m =
      gen B X i m ≫ (diagonal (x.app i) - diagonal ((fromBase B (baseMap ε x)).app i)) m m := by
  have h : pre (unitAt B X i) (objectsLin ε x i) =
      post (discard ε Y i)
        (pre (unitAt B X ⦋0⦌) (x.squares.path (head i)).hom -
         pre (unitAt B X i) (x.squares.path (tail i)).hom) := by
    funext p q
    exact prolong_gen (𝟙 i) _
  have w := congrArg (vertical true) h
  rw [vert_pre, vert_post, map_sub, vert_pre, vert_pre, track_vertical, track_vertical] at w
  have z := congrFun (congrFun w m) m
  change gen B X i m ≫ vertical true (objectsLin ε x i) m m = _ at z
  rw [z]
  simp only [pre, post, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, diagonal_apply,
    HomologicalComplex.comp_f, unitAt, discard, Preadditive.comp_sub,
    Preadditive.sub_comp, gen_base, baseMap]
  simp only [← Category.assoc, gen_op]
  simp only [Category.assoc]
  change _ = _ - (enter B X).f m ≫ (x.app ⦋0⦌).f m ≫ (leaveLin ε Y).f m ≫ gen B Y i m
  have l := head_eval ε Y i m
  have r := lower_section ε hε Y m i
  unfold op at l r
  rw [l, r, Category.comp_id]
  change _ = _ - gen B X ⦋0⦌ m ≫ (x.app ⦋0⦌).f m ≫ (leaveLin ε Y).f m ≫ gen B Y i m
  abel

theorem arrow_d (a : i ⟶ j) (m n : ℕ) :
    gen B X i m ≫ vertical false (arrowsLin ε x i j a) m n =
      -primitive₂ ε (nextOne (arrowsAt x m n)) a := by
  have h : pre (unitAt B X i) (arrowsLin ε x i j a) =
      -post (discard ε Y j)
        (pre (unitAt B X ⦋0⦌) (x.binary.face (head i) (shift a)).hom -
         pre (unitAt B X i) (x.binary.face (tail i) (shift a)).hom +
         pre (unitAt B X i) (x.binary.face a (tail j)).hom) := by
    funext p q
    exact prolong_gen a (-(primitive₂ ε (pairsAt x p q) a))
  have w := congrArg (vertical false) h
  rw [vert_pre, map_neg, vert_post, map_add, map_sub, vert_pre, vert_pre, vert_pre] at w
  have z := congrFun (congrFun w m) n
  simp only [Pi.neg_apply, post, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.sub_apply, on_binary] at z
  exact z

variable (t : Ternary (A := A) (B := B) (tensorActions B X) (tensorActions B Y) x)

def pairsLin : Pairs D E :=
  fun _ _ _ a b m n => prolong (B := B) X Y (a ≫ b) m n (primitive₃ (M := X.X m) (Y := Y) (n := n) ε
        (triplesAt (X := X) (Y := Y) x t m n) a b)

/-- Replace the zero pair column of the primitive for closed rows by
the contribution of the actual ternary choices, with their unit faces. -/
def homotopyTerm : layer U V (-1) :=
  ⟨⟨(objectsLin ε x, arrowsLin ε x, pairsLin ε x t), by
    have h := (primitive ε x).val.property
    refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, ?_, ?_⟩
    · intro i j k a b m n e
      have hz : ∀ {i j k l} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l), (t.fill a b c).hom m n = 0 :=
        fun a b c => (t.fill a b c).zero _ _ (by omega)
      simp [pairsLin, primitive₃, triplesAt, hz, prolong_zero]
    · intro i j a
      funext m n
      change pairsLin ε x t i i j (𝟙 i) a m n = 0
      unfold pairsLin primitive₃
      rw [shift_id]
      simp [triplesAt, t.first, t.mid, prolong_zero]
    · intro i j a
      funext m n
      change pairsLin ε x t i j j a (𝟙 j) m n = 0
      unfold pairsLin primitive₃
      rw [shift_id]
      simp [triplesAt, t.mid, t.last, prolong_zero]⟩, by
    have h : (primitive ε x).val.val ∈ compatible U V := (primitive ε x).property
    exact ⟨h.1,h.2.1,fun i j k a b => prolong_along (a ≫ b)
      (fun m n => primitive₃ (M := X.X m) (Y := Y) (n := n) ε
        (triplesAt (X := X) (Y := Y) x t m n) a b)⟩⟩

theorem pair_d (a : i ⟶ j) (b : j ⟶ k) (m n : ℕ) :
    gen B X i m ≫ vertical true (pairsLin ε x t i j k a b) m n =
      primitive₃ (M := X.X m) (Y := Y) (n := n) ε (nextTwo (pairsAt x m n)) a b := by
  have h : pre (unitAt B X i) (pairsLin ε x t i j k a b) =
      post (discard ε Y k)
        (pre (unitAt B X ⦋0⦌) (t.fill (head i) (shift a) (shift b)).hom -
         pre (unitAt B X i) (t.fill (tail i) (shift a) (shift b)).hom +
         pre (unitAt B X i) (t.fill a (tail j) (shift b)).hom -
         pre (unitAt B X i) (t.fill a b (tail k)).hom) := by
    funext p q
    exact prolong_gen (a ≫ b) (primitive₃ (M := X.X p) (Y := Y) (n := q) ε
      (triplesAt (X := X) (Y := Y) x t p q) a b)
  have w := congrArg (vertical true) h
  rw [vert_pre, vert_post, map_sub (vertical true), map_add (vertical true), map_sub (vertical true), vert_pre, vert_pre, vert_pre, vert_pre] at w
  have z := congrFun (congrFun w m) n
  simp only [post, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.sub_apply, on_ternary] at z
  exact z

include hε

theorem arrow_eq (a : i ⟶ j) (m n : ℕ) :
    gen B X i m ≫ (hZero D E (objectsLin ε x) i j a -
      vertical false (arrowsLin ε x i j a)) m n = gen B X i m ≫ (x.squares.path a).hom m n := by
  rw [Pi.sub_apply, Pi.sub_apply, Preadditive.comp_sub, arrow_d, sub_neg_eq_add]
  have h : gen B X i m ≫ hZero D E (objectsLin ε x) i j a m n =
      primitive₁ ε (arrowsAt x m n) j - primitive₁ ε (arrowsAt x m n) i ≫ op B Y n a := by
    change gen B X i m ≫ (((D).map a).f m ≫ objectsLin ε x j m n -
      objectsLin ε x i m n ≫ ((E).map a).f n) = _
    rw [Preadditive.comp_sub, ← Category.assoc, gen_op, ← Category.assoc]
    dsimp only [objectsLin, primitive]
    rw [prolong_gen, prolong_gen]
  rw [h]
  exact prism₁ ε hε _ a

theorem pair_eq (a : i ⟶ j) (b : j ⟶ k) (m n : ℕ) :
    gen B X i m ≫ (vertical true (pairsLin ε x t i j k a b) -
      hOne D E (arrowsLin ε x) i j k a b) m n =
        gen B X i m ≫ (x.binary.face a b).hom m n := by
  rw [Pi.sub_apply, Pi.sub_apply, Preadditive.comp_sub, pair_d]
  let r := pairsAt x m n
  have h : gen B X i m ≫ hOne D E (arrowsLin ε x) i j k a b m n =
      -(primitive₂ ε r b - primitive₂ ε r (a ≫ b) + primitive₂ ε r a ≫ op B Y n b) := by
    change gen B X i m ≫ (((D).map a).f m ≫ arrowsLin ε x j k b m n -
      arrowsLin ε x i k (a ≫ b) m n + arrowsLin ε x i j a m n ≫ ((E).map b).f n) = _
    rw [Preadditive.comp_add, Preadditive.comp_sub, ← Category.assoc, gen_op, ← Category.assoc]
    dsimp only [arrowsLin, primitive]
    rw [prolong_gen, prolong_gen, prolong_gen, Preadditive.neg_comp]
    unfold r op
    abel
  rw [h, sub_neg_eq_add]
  exact prism₂ ε hε r a b

/-- Equality of normalized cochains, before passing to H⁰. -/
theorem boundary (hx : coordinates x ∈ compatible U V) :
    differential U V (-1) (homotopyTerm ε x t) =
      scalarPack U V x hx - scalarPack U V (fromBase B (baseMap ε x))
        (fromBase_mem B (baseMap ε x)) := by
  let z := differential U V (-1) (homotopyTerm ε x t)
  have hz : z.val.val ∈ compatible U V := z.property
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    have h := fromBase_mem B (baseMap ε x)
    apply along_ext (𝟙 i) (hz.1 i) (Submodule.sub_mem _ (hx.1 i) (h.1 i))
    intro m n
    by_cases w : m = n
    · subst n
      exact object_d ε x hε i m
    · change gen B X i m ≫ vertical true (objectsLin ε x i) m n =
        gen B X i m ≫ (diagonal (x.app i) - diagonal ((fromBase B (baseMap ε x)).app i)) m n
      rw [vert_support true ((primitive ε x).val.property.1 i) m n (by omega)]
      simp [diagonal,w]
  · funext i j a
    change z.val.val.2.1 i j a = (x.squares.path a).hom - 0
    rw [sub_zero]
    apply along_ext a (hz.2.1 i j a) (hx.2.1 i j a)
    exact arrow_eq ε x hε a
  · funext i j k a b
    change z.val.val.2.2 i j k a b = (x.binary.face a b).hom - 0
    rw [sub_zero]
    apply along_ext (a ≫ b) (hz.2.2 i j k a b) (hx.2.2 i j k a b)
    exact pair_eq ε x hε t a b

theorem corrected (hx : coordinates x ∈ compatible U V) (t : Ternary (A := A) (B := B) (tensorActions B X) (tensorActions B Y) x) :
    scalarClass U V x hx = send B (baseMap ε x) := by
  unfold send
  exact (scalar_eq _ _ _ _ _ _).mpr ⟨_, boundary ε x hε t hx⟩

theorem image_iff [Module.FaithfullyFlat A B] (z : (target B X Y).homology 0) :
    Extends U V z ↔ z ∈ LinearMap.range (sectionQ B X Y) := by
  constructor
  · rintro ⟨y,hy,rfl,⟨w⟩⟩
    exact ⟨(nulls X Y).mkQ (baseMap ε y), (corrected ε y hε hy w).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨f,rfl⟩ := (nulls X Y).mkQ_surjective w
    rw [section_mk]
    exact base_extends B f

theorem projector [Module.FaithfullyFlat A B] (z : (target B X Y).homology 0) :
    Extends U V z ↔ sectionQ B X Y (readLin ε X Y z) = z := by
  rw [image_iff ε hε]
  constructor
  · rintro ⟨w,rfl⟩
    rw [left_inverse ε hε w]
  · exact fun h => ⟨_,h⟩

omit hε in
theorem field_iff {K L : Type u} [Field K] [CommRing L] [Algebra K L] [Nontrivial L]
    {P Q : Complex K} (z : (target L P Q).homology 0) :
    Extends (tensorActions L P) (tensorActions L Q) z ↔
      z ∈ LinearMap.range (sectionQ L P Q) := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine image_iff p ?_ z
  simpa using DFunLike.congr_fun hp 1

end
end GLCAmitsurBarLinear
