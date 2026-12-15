import GLCAffineSpecFaces
import GLCAffineSpecFrames

/-! Projection tests for the order of the three geometric faces. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffineSpecRecognition

namespace GLCAffineSpecBraid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 600

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C]
local notation "L" => (B ⊗[A] B)
local notation "T" => (L ⊗[A] B)
local notation "Sp[" X "]" => Spec (CommRingCat.of X)
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "s" => second A B
local notation "t" => first A B
local notation "Y[" i "]" => pullback (endpoint A B i) p
local notation "π[" i "]" => pullback.fst (endpoint A B i) p
local notation "x[" i "]" => pullback.snd (endpoint A B i) p
variable (e : OverIso A B C)
variable [Algebra A C] [IsScalarTower A B C]
local notation "E" => (B ⊗[A] C)
local notation "W" => (B ⊗[A] E)
local notation "H" => headB A B C
local notation "D" => rest A B C
local notation "b₀" => outer A B C
local notation "c₀" => inner A B C
local notation "S" => flipSlots A B C
local notation "M" => act A B C e
local notation "k₁" => endpoint A B Slot.first
local notation "k₂" => endpoint A B Slot.second
local notation "k₃" => endpoint A B Slot.third
local notation "Z₃" => Y[Slot.third]
local notation "Z₁" => Y[Slot.first]
variable {Z : Scheme.{u}}

/-- The two free slots are i and j. The C component lies at k. A frame
is specified entirely by the three geometric projection equations. -/
structure Frame (i j k : Slot) (w : Z ⟶ Sp[W]) (z : Z ⟶ Y[k]) : Prop where
  left : w ≫ H = z ≫ π[k] ≫ endpoint A B i
  right : w ≫ D ≫ b₀ = z ≫ π[k] ≫ endpoint A B j
  coord : w ≫ D ≫ c₀ = z ≫ x[k]

variable {i j k : Slot}

omit [IsScalarTower A B C] in
theorem flip_frame {w : Z ⟶ Sp[W]} {z : Z ⟶ Y[k]} (h : Frame A B C i j k w z) :
    Frame A B C j i k (w ≫ S) z := by
  constructor
  · rw [Category.assoc, flip_head, h.right]
  · rw [Category.assoc, flip_outer, h.left]
  · rw [Category.assoc, flip_inner, h.coord]

/-- The base change along a pair (i,j) acts on the inner two coordinates.
The other free slot k is fixed. -/
theorem move_frame (q : Sp[T] ⟶ Sp[L])
    (hi : q ≫ t = endpoint A B i) (hj : q ≫ s = endpoint A B j)
    {w : Z ⟶ Sp[W]} {z : Z ⟶ Y[j]} (h : Frame A B C k i j w z) :
    Frame A B C k j i (w ≫ M) (z ≫ (face A B C e q hi hj).hom) := by
  have pair : w ≫ D = z ≫ back A B C q hj ≫ fromSecond A B C := by
    apply (pair_pb A B C).hom_ext
    · simp only [Category.assoc, second_outer]
      rw [← Category.assoc (back A B C q hj), back_fst, Category.assoc, hi, h.right]
    · simp only [Category.assoc, second_inner, back_snd, h.coord]
  have moved : (w ≫ M) ≫ D = z ≫ back A B C q hj ≫ e.val.hom ≫ fromFirst A B C := by
    rw [Category.assoc, act_rest, ← Category.assoc, pair]
    simp only [Category.assoc, change_pair]
  constructor
  · rw [Category.assoc, act_head, h.left, Category.assoc,
      ← Category.assoc (face A B C e q hi hj).hom, face_fst]
  · rw [← Category.assoc, moved]
    simp only [Category.assoc, first_outer]
    rw [← Category.assoc e.val.hom, e.property, ← Category.assoc (back A B C q hj),
      back_fst, Category.assoc, hj, ← Category.assoc (face A B C e q hi hj).hom, face_fst]
  · rw [← Category.assoc, moved]
    simp only [Category.assoc, first_inner, face_snd]

theorem via_second {w : Z ⟶ Sp[W]} {z : Z ⟶ Z₃} (h : Frame A B C .first .second .third w z) :
    Frame A B C .third .second .first (w ≫ M ≫ S ≫ M)
      (z ≫ (face23 A B C e).hom ≫ (face12 A B C e).hom) := by
  have h₂ := move_frame A B C e (i := .second) (j := .third) (pair₂₃ A B)
    (pair₂₃_first A B) (pair₂₃_second A B) h
  have h₁ := move_frame A B C e (i := .first) (j := .second) (pair₁₂ A B)
    rfl rfl (flip_frame A B C h₂)
  simpa only [Category.assoc, face12, face23] using h₁

theorem direct {w : Z ⟶ Sp[W]} {z : Z ⟶ Z₃} (h : Frame A B C .first .second .third w z) :
    Frame A B C .third .second .first (w ≫ S ≫ M ≫ S)
      (z ≫ (face13 A B C e).hom) := by
  have h₁ := move_frame A B C e (i := .first) (j := .third) (pair₁₃ A B)
    (pair₁₃_first A B) (pair₁₃_second A B) (flip_frame A B C h)
  simpa only [Category.assoc, face13] using flip_frame A B C h₁

theorem frame_unique {w w' : Z ⟶ Sp[W]} {z : Z ⟶ Y[k]}
    (h : Frame A B C i j k w z) (h' : Frame A B C i j k w' z) : w = w' := by
  apply (frame_pb A B C).hom_ext
  · rw [h.left, h'.left]
  apply (pair_pb A B C).hom_ext
  · rw [Category.assoc, Category.assoc, h.right, h'.right]
  · rw [Category.assoc, Category.assoc, h.coord, h'.coord]

omit [IsScalarTower A B C] in
theorem endpoint_unique {w : Z ⟶ Sp[W]} {z z' : Z ⟶ Z₁}
    (h : Frame A B C .third .second .first w z)
    (h' : Frame A B C .third .second .first w z') : z = z' := by
  apply pullback.hom_ext
  · apply (triple_isPullback A B).hom_ext
    · apply (GLCAffineOverlapScheme.isPullback A B).hom_ext
      · change ((z ≫ π[Slot.first]) ≫ pair₁₂ A B) ≫ t =
          ((z' ≫ π[Slot.first]) ≫ pair₁₂ A B) ≫ t
        rw [Category.assoc _ (pair₁₂ A B), Category.assoc _ (pair₁₂ A B)]
        change (z ≫ π[Slot.first]) ≫ k₁ = (z' ≫ π[Slot.first]) ≫ k₁
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
          ← Category.assoc, ← h.coord, ← h'.coord]
      · simpa only [endpoint, Category.assoc] using h.right.symm.trans h'.right
    · simpa only [endpoint, Category.assoc] using h.left.symm.trans h'.left
  · exact h.coord.symm.trans h'.coord

/-- Spec of the triple tensor supplies all three component maps. -/
theorem start_tensor :
    ∃ z : Sp[W] ⟶ Z₃, Frame A B C .first .second .third (𝟙 _) z := by
  have ab : H ≫ cover A B = (D ≫ b₀) ≫ cover A B := by
    rw [Category.assoc, (frame_pb A B C).w]
  let r := (GLCAffineOverlapScheme.isPullback A B).lift H (D ≫ b₀) ab
  have ac : r ≫ t ≫ cover A B = ((D ≫ c₀) ≫ p) ≫ cover A B := by
    rw [← Category.assoc r, show r ≫ t = H from IsPullback.lift_fst _ _ _ _, ab,
      Category.assoc, (pair_pb A B C).w]
    simp only [Category.assoc]
  let u₀ := (triple_isPullback A B).lift r ((D ≫ c₀) ≫ p) ac
  have hu : u₀ ≫ k₃ = (D ≫ c₀) ≫ p := IsPullback.lift_snd _ _ _ _
  refine ⟨pullback.lift u₀ (D ≫ c₀) hu, ?_⟩
  constructor
  · simp only [Category.id_comp, pullback.lift_fst_assoc, endpoint, u₀, r,
      IsPullback.lift_fst_assoc, IsPullback.lift_fst]
  · simp only [Category.id_comp, pullback.lift_fst_assoc, endpoint, u₀, r,
      IsPullback.lift_fst_assoc, IsPullback.lift_snd]
  · rw [Category.id_comp, pullback.lift_snd]

/-- The third endpoint likewise has a canonical description by the two
free coordinates and its projection to Spec C. -/
theorem start_endpoint :
    ∃ w : Z₃ ⟶ Sp[W], Frame A B C .first .second .third w (𝟙 _) := by
  have h₁₂ : k₁ ≫ cover A B = k₂ ≫ cover A B := by
    simp only [endpoint, Category.assoc, (GLCAffineOverlapScheme.isPullback A B).w]
  have h₁₃ : k₁ ≫ cover A B = k₃ ≫ cover A B := by
    change (pair₁₂ A B ≫ t) ≫ cover A B = point₃ A B ≫ cover A B
    rw [Category.assoc, (triple_isPullback A B).w]
  have h₂₃ : (π[Slot.third] ≫ k₂) ≫ cover A B = x[Slot.third] ≫ p ≫ cover A B := by
    rw [Category.assoc, ← h₁₂, h₁₃, ← Category.assoc, pullback.condition, Category.assoc]
  let r := (pair_pb A B C).lift _ _ h₂₃
  have hr : r ≫ b₀ = π[Slot.third] ≫ k₂ := IsPullback.lift_fst _ _ _ _
  have h₁ : (π[Slot.third] ≫ k₁) ≫ cover A B = r ≫ b₀ ≫ cover A B := by
    rw [← Category.assoc r, hr, Category.assoc, h₁₂, Category.assoc]
  refine ⟨(frame_pb A B C).lift _ _ h₁, ?_⟩
  constructor
  · rw [Category.id_comp, IsPullback.lift_fst]
  · rw [Category.id_comp, ← Category.assoc, IsPullback.lift_snd, hr]
  · rw [Category.id_comp, ← Category.assoc, IsPullback.lift_snd]
    exact IsPullback.lift_snd _ _ _ _

end
end GLCAffineSpecBraid
