import GLCAmitsurBarVerticalPair

/-! The restriction image for the first higher extension with arbitrary
internal differentials. -/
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


theorem read_arrow (a : i ⟶ j) (m n : ℕ) :
    gen B X i m ≫ (hZero D E (objPart x e) i j a -
      vertical false (arrowPart x e i j a)) m n = gen B X i m ≫ (x.squares.path a).hom m n := by
  rw [Pi.sub_apply, Pi.sub_apply, Preadditive.comp_sub, d_arrow, sub_neg_eq_add]
  have h : gen B X i m ≫ hZero D E (objPart x e) i j a m n =
      kOne e (arrowsAt x m n) j - kOne e (arrowsAt x m n) i ≫ op B Y n a := by
    change gen B X i m ≫ (((D).map a).f m ≫ objPart x e j m n -
      objPart x e i m n ≫ ((E).map a).f n) = _
    rw [Preadditive.comp_sub, ← Category.assoc, gen_op, ← Category.assoc]
    unfold objPart
    rw [prolong_gen, prolong_gen]
  rw [h]
  exact prism_one e _ a

theorem read_pair (t : Ternary (A := A) (B := B) (tensorActions B X) (tensorActions B Y) x) (a : i ⟶ j) (b : j ⟶ k) (m n : ℕ) :
    gen B X i m ≫ (vertical true (pairPart x t e i j k a b) -
      hOne D E (arrowPart x e) i j k a b) m n =
        gen B X i m ≫ (x.binary.face a b).hom m n := by
  rw [Pi.sub_apply, Pi.sub_apply, Preadditive.comp_sub, d_pair]
  let r := pairsAt x m n
  have h : gen B X i m ≫ hOne D E (arrowPart x e) i j k a b m n =
      -(kTwo e r b - kTwo e r (a ≫ b) + kTwo e r a ≫ op B Y n b) := by
    change gen B X i m ≫ (((D).map a).f m ≫ arrowPart x e j k b m n -
      arrowPart x e i k (a ≫ b) m n + arrowPart x e i j a m n ≫ ((E).map b).f n) = _
    rw [Preadditive.comp_add, Preadditive.comp_sub, ← Category.assoc, gen_op, ← Category.assoc]
    unfold arrowPart
    rw [prolong_gen, prolong_gen, prolong_gen, Preadditive.neg_comp]
    unfold r op
    abel
  rw [h, sub_neg_eq_add]
  exact prism_two e r a b

include e in
theorem corrected (hx : coordinates x ∈ compatible U V) (t : Ternary (A := A) (B := B) (tensorActions B X) (tensorActions B Y) x) :
    scalarClass U V x hx = send B (evaluate x e) := by
  unfold send
  apply (scalar_eq _ _ _ _ _ _).mpr
  refine ⟨totalCorrection x t e, ?_⟩
  let z := differential U V (-1) (totalCorrection x t e)
  have hz : z.val.val ∈ compatible U V := z.property
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    have h := fromBase_mem B (evaluate x e)
    apply along_ext (𝟙 i) (hz.1 i) (Submodule.sub_mem _ (hx.1 i) (h.1 i))
    intro m n
    by_cases w : m = n
    · subst n
      exact d_object e x i m
    · change gen B X i m ≫ vertical true (objPart x e i) m n =
        gen B X i m ≫ (diagonal (x.app i) - diagonal ((fromBase B (evaluate x e)).app i)) m n
      rw [vert_support true (obj_support x e i) m n (by omega)]
      simp [diagonal,w]
  · funext i j a
    change z.val.val.2.1 i j a = (x.squares.path a).hom - 0
    rw [sub_zero]
    apply along_ext a (hz.2.1 i j a) (hx.2.1 i j a)
    exact read_arrow e x a
  · funext i j k a b
    change z.val.val.2.2 i j k a b = (x.binary.face a b).hom - 0
    rw [sub_zero]
    apply along_ext (a ≫ b) (hz.2.2 i j k a b) (hx.2.2 i j k a b)
    exact read_pair e x t a b

variable [Module.FaithfullyFlat A B]
include e

theorem image_iff (z : (target B X Y).homology 0) :
    Extends U V z ↔ z ∈ LinearMap.range (sectionQ B X Y) := by
  constructor
  · rintro ⟨y,hy,rfl,⟨t⟩⟩
    exact ⟨(nulls X Y).mkQ (evaluate y e), (corrected e y hy t).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨f,rfl⟩ := (nulls X Y).mkQ_surjective w
    rw [section_mk]
    exact base_extends B f

theorem projector (z : (target B X Y).homology 0) :
    Extends U V z ↔ sectionQ B X Y (read X Y e z) = z := by
  rw [image_iff e]
  constructor
  · rintro ⟨w,rfl⟩
    rw [retraction e]
  · exact fun h => ⟨_,h⟩

end
end GLCAmitsurBarVertical
