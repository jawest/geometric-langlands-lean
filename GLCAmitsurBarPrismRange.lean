import GLCAmitsurBarPrismClose
import GLCAmitsurBarSection

/-! Image of restriction to the two-skeleton when both differentials vanish. -/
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

open GLCAmitsurBarObstruction GLCAmitsurNaturalityCell
variable (hX : ∀ m n, X.d m n = 0) (hY : ∀ m n, Y.d m n = 0)


variable [Module.FaithfullyFlat A B]
include hX hY e
theorem corrected (hx : coordinates x ∈ compatible U V) (t : Ternary U V x) :
    scalarClass U V x hx = send B (recovered x hX hY hx) := by
  unfold send
  apply (scalar_eq _ _ _ _ _ _).mpr
  refine ⟨correction x e, ?_⟩
  let z := differential U V (-1) (correction x e)
  have hz : z.val.val ∈ compatible U V := z.property
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    change vertical true (objPart x e i) = diagonal (x.app i) -
      diagonal ((fromBase B (recovered x hX hY hx)).app i)
    rw [recovered_app, sub_self]
    exact vert_zero (B := B) hX hY _ _ _ _
  · funext i j a
    change z.val.val.2.1 i j a = (x.squares.path a).hom - 0
    rw [sub_zero]
    apply along_ext a (hz.2.1 i j a) (hx.2.1 i j a)
    intro m n
    change gen B X i m ≫ (hZero D E (objPart x e) i j a -
      vertical false (arrowPart x e i j a)) m n = _
    rw [vert_zero (B := B) hX hY, sub_zero]
    exact one_read e x m n (close_one x hX hY m n) a
  · funext i j k a b
    change z.val.val.2.2 i j k a b = (x.binary.face a b).hom - 0
    rw [sub_zero]
    apply along_ext (a ≫ b) (hz.2.2 i j k a b) (hx.2.2 i j k a b)
    intro m n
    change gen B X i m ≫ (vertical true (0 : Entries ((D).obj i) ((E).obj k)) -
      hOne D E (arrowPart x e) i j k a b) m n = _
    rw [map_zero,zero_sub]
    exact two_read e x m n (close_two x hX hY t m n) a b

omit hX hY e [Module.FaithfullyFlat A B] in
theorem base_extends (B : Type u) [CommRing B] [Algebra A B] (f : X ⟶ Y) :
    Extends (tensorActions B X) (tensorActions B Y) (send B f) := by
  apply (extends_iff _ _ _).mpr
  intro i j k l a b c
  apply (zero_iff _ _ a b c (fromBase B f) (fromBase_mem B f)).mpr
  refine ⟨⟨0,fun _ _ _ => rfl,?_⟩,Submodule.zero_mem _⟩
  intro q
  simp [defect,fromBase,stationaryFamily,dThree]

/-- For these complexes, imposing all ternary equations leaves exactly the
strict summand. This concerns the image at the two-skeleton, not the set of
ternary choices or any further totalization. -/
theorem image_iff (z : (target B X Y).homology 0) :
    Extends U V z ↔ z ∈ LinearMap.range (sectionQ B X Y) := by
  constructor
  · rintro ⟨y,hy,rfl,⟨t⟩⟩
    exact ⟨(nulls X Y).mkQ (recovered y hX hY hy), (corrected e y hX hY hy t).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨f,rfl⟩ := (nulls X Y).mkQ_surjective w
    rw [section_mk]
    exact base_extends B f

theorem projector (z : (target B X Y).homology 0) :
    Extends U V z ↔ sectionQ B X Y (read X Y e z) = z := by
  rw [image_iff e hX hY]
  constructor
  · rintro ⟨w,rfl⟩
    rw [retraction e]
  · exact fun h => ⟨_,h⟩

end
end GLCAmitsurBarPrism
