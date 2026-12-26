import GLCAmitsurBarLinear
import GLCAmitsurBarLinearRead
import GLCAmitsurBarPrismRange
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The tetrahedral extension test for the three-column semilinear H⁰,
for zero-differential complexes and a linear splitting of the unit.
Over a field the splitting need not be supplied. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarLinear
open GLCAmitsurNaturalityCell GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
  GLCAmitsurBarPrism GLCAmitsurBarObstruction
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k : SimplexCategory}

variable {X Y : Complex A}
local notation "U" => tensorActions B X
local notation "V" => tensorActions B Y
local notation "D" => diagramOf B X
local notation "E" => diagramOf B Y
variable (ε : B →ₗ[A] A) (x : Family (A := A) (diagramOf B X) (diagramOf B Y))

/-- Extend the primitives on generators semilinearly. The arrow part
has the minus sign of the total differential on the pair column. -/
def primitive : layer U V (-1) :=
  let f := fun i m n => primitive₁ ε (arrowsAt (B := B) (X := X) (Y := Y) x m n) i
  let g := fun (i j : SimplexCategory) (a : i ⟶ j) m n => -primitive₂ ε (pairsAt (B := B) (X := X) (Y := Y) x m n) a
  ⟨⟨(fun i m n => prolong (B := B) X Y (𝟙 i) m n (f i m n),
      fun i j a m n => prolong (B := B) X Y a m n (g i j a m n), 0), by
    refine ⟨?_, ?_, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · intro i m n h
      have hz : ∀ {i j} (a : i ⟶ j), (x.squares.path a).hom m n = 0 :=
        fun a => (x.squares.path a).zero _ _ (show n+1 ≠ m by omega)
      simp [f, primitive₁, arrowsAt, hz, prolong_zero]
    · intro i j a m n h
      have hz : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k), (x.binary.face a b).hom m n = 0 :=
        fun a b => (x.binary.face a b).zero _ _ (by omega)
      simp [g, primitive₂, pairsAt, hz, prolong_zero]
    · intro i j k a b m n h; rfl
    · intro i
      funext m n
      have hl : ∀ {i j} (a : i ⟶ j), pairsAt (B := B) (X := X) (Y := Y) x m n i i j (𝟙 i) a = 0 := by
        intros; simp [pairsAt, x.left]
      have hr : ∀ {i j} (a : i ⟶ j), pairsAt (B := B) (X := X) (Y := Y) x m n i j j a (𝟙 j) = 0 := by
        intros; simp [pairsAt, x.right]
      have h : g i i (𝟙 i) m n = 0 := by simp [g, primitive₂, shift_id, hl, hr]
      change prolong (B := B) X Y (𝟙 i) m n (g i i (𝟙 i) m n) = 0
      rw [h, prolong_zero]⟩, by
    exact ⟨fun i => prolong_along (𝟙 i) (f i), fun i j a => prolong_along a (g i j a),
      fun _ _ _ _ _ => Submodule.zero_mem _⟩⟩

variable (hε : ε 1 = 1) (hX : ∀ m n, X.d m n = 0) (hY : ∀ m n, Y.d m n = 0)
include hε hX hY

/-- The comparison holds with any given base map agreeing on objects. -/
theorem reduce_to (hx : coordinates x ∈ compatible U V) (t : Ternary U V x)
    (f : X ⟶ Y) (hf : ∀ i, (fromBase B f).app i = x.app i) :
    scalarClass U V x hx = send B f := by
  unfold send
  apply (scalar_eq _ _ _ _ _ _).mpr
  refine ⟨primitive ε x, ?_⟩
  let z := differential U V (-1) (primitive ε x)
  have hz : z.val.val ∈ compatible U V := z.property
  let u := (primitive ε x).val.val.1
  let v := (primitive ε x).val.val.2.1
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    change vertical true (u i) = diagonal (x.app i) - diagonal ((fromBase B f).app i)
    rw [hf, sub_self]
    exact vert_zero (B := B) hX hY _ _ _ _
  · funext i j a
    change z.val.val.2.1 i j a = (x.squares.path a).hom - 0
    rw [sub_zero]
    apply along_ext a (hz.2.1 i j a) (hx.2.1 i j a)
    intro m n
    change gen B X i m ≫ (hZero D E u i j a - vertical false (v i j a)) m n = _
    rw [vert_zero (B := B) hX hY, sub_zero]
    change gen B X i m ≫ (((D).map a).f m ≫ u j m n - u i m n ≫ ((E).map a).f n) = _
    rw [Preadditive.comp_sub, ← Category.assoc, gen_op, ← Category.assoc]
    dsimp only [u, primitive]
    rw [prolong_gen, prolong_gen]
    exact primitive₁_spec ε hε _ (close_one x hX hY m n) a
  · funext i j k a b
    change z.val.val.2.2 i j k a b = (x.binary.face a b).hom - 0
    rw [sub_zero]
    apply along_ext (a ≫ b) (hz.2.2 i j k a b) (hx.2.2 i j k a b)
    intro m n
    change gen B X i m ≫ (vertical true (0 : Entries ((D).obj i) ((E).obj k)) -
      hOne D E v i j k a b) m n = _
    rw [map_zero, zero_sub]
    change gen B X i m ≫ (-(((D).map a).f m ≫ v j k b m n -
      v i k (a ≫ b) m n + v i j a m n ≫ ((E).map b).f n)) = _
    rw [Preadditive.comp_neg, Preadditive.comp_add, Preadditive.comp_sub,
      ← Category.assoc, gen_op, ← Category.assoc]
    dsimp only [v, primitive]
    rw [prolong_gen, prolong_gen, prolong_gen, Preadditive.neg_comp]
    change _ = pairsAt (B := B) (X := X) (Y := Y) x m n i j k a b
    rw [← primitive₂_spec ε hε _ (close_two x hX hY t m n) a b]
    abel

/-- This is an image statement at the two-skeleton. Higher choices
and the full totalization are outside the assertion. -/
theorem image_linear [Module.FaithfullyFlat A B] (z : (target B X Y).homology 0) :
    Extends U V z ↔ z ∈ LinearMap.range (sectionQ B X Y) := by
  constructor
  · rintro ⟨y,hy,rfl,⟨t⟩⟩
    exact ⟨(nulls X Y).mkQ (recovered y hX hY hy),
      (reduce_to ε y hε hX hY hy t _ (recovered_app y hX hY hy)).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨f,rfl⟩ := (nulls X Y).mkQ_surjective w
    rw [section_mk]
    exact base_extends B f

theorem fixed_point [Module.FaithfullyFlat A B] (z : (target B X Y).homology 0) :
    Extends U V z ↔ sectionQ B X Y (readLin ε X Y z) = z := by
  rw [image_linear ε hε hX hY]
  constructor
  · rintro ⟨w, rfl⟩
    rw [left_inverse ε hε w]
  · exact fun h => ⟨_, h⟩

omit hε hX hY in
theorem image_field {K L : Type u} [Field K] [CommRing L] [Algebra K L] [Nontrivial L]
    {P Q : Complex K}
    (hP : ∀ m n, P.d m n = 0) (hQ : ∀ m n, Q.d m n = 0)
    (z : (target L P Q).homology 0) :
    Extends (tensorActions L P) (tensorActions L Q) z ↔
      z ∈ LinearMap.range (sectionQ L P Q) := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine image_linear p ?_ hP hQ z
  have h := DFunLike.congr_fun hp 1
  simpa using h

end
end GLCAmitsurBarLinear
