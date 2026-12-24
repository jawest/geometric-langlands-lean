import GLCAmitsurBarPrismLift

/-! Closed rows for complexes with zero differentials. -/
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

theorem stage_d (B : Type u) [CommRing B] [Algebra A B]
    (h : ∀ m n, X.d m n = 0) (i : SimplexCategory) (m n : ℕ) :
    ((diagramOf B X).obj i).d m n = 0 := by
  let L := tensorFunctor (scalarObj (A := A) (B := B) i.len)
  change L.map (X.d m n) = 0
  rw [h, Functor.map_zero]

include hX hY

theorem square (a : i ⟶ j) : (D).map a ≫ x.app j = x.app i ≫ (E).map a := by
  apply HomologicalComplex.hom_ext
  intro m
  have h := (x.squares.path a).comm m
  rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel m (m+1) from rfl), prevD_nat,
    stage_d B hX, stage_d B hY, Limits.zero_comp, Limits.comp_zero,
    zero_add, zero_add] at h
  exact h

theorem close_one (m n : ℕ) : ClosedOne (arrowsAt (B := B) (X := X) (Y := Y) x m n) := by
  intro i j k a b
  by_cases z : n+1 = m
  · subst m
    have h := (x.binary.face a b).comm n
    rw [paste_hom, stage_d B hX, stage_d B hY, Limits.zero_comp,
      Limits.comp_zero, sub_zero, sub_eq_zero] at h
    unfold arrowsAt
    rw [← h, Preadditive.comp_add, ← Category.assoc, gen_op, Category.assoc]
  · have hz : ∀ {i j} (a : i ⟶ j), (x.squares.path a).hom m n = 0 :=
      fun a => (x.squares.path a).zero m n z
    simp [arrowsAt,hz]

theorem close_two (t : Ternary U V x) (m n : ℕ) : ClosedTwo (pairsAt (B := B) (X := X) (Y := Y) x m n) := by
  intro i j k l a b c
  by_cases z : n+2 = m
  · subst m
    have h := (t.fill a b c).comm n
    rw [dThree, stage_d B hX, stage_d B hY, Limits.zero_comp,
      Limits.comp_zero, zero_add] at h
    unfold defect at h
    have eq := congrArg (fun y => gen B X i (n+2) ≫ y) h
    dsimp only at eq
    rw [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.comp_sub,
      ← Category.assoc, gen_op, ← Category.assoc (gen B X i (n+2)) _ (((E).map c).f n), Limits.comp_zero] at eq
    unfold pairsAt
    rw [← sub_eq_zero]
    unfold op
    rw [← neg_zero, ← eq]
    abel
  · have hz : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k), (x.binary.face a b).hom m n = 0 :=
      fun a b => (x.binary.face a b).zero _ _ z
    simp [pairsAt,hz]

theorem vert_zero (i j : SimplexCategory) (o : Bool) (v : Entries ((D).obj i) ((E).obj j)) :
    vertical o v = 0 := by
  funext m n
  simp [vertical, stage_d B hX, stage_d B hY]

open GLCAmitsurCanonicalTracks



/-- Reuse faithfully flat recovery of strict homogeneous components. -/
def piece (hx : coordinates x ∈ compatible U V) (m : ℕ) : Component B X Y m m where
  val p := (x.app ⦋p⦌).f m
  face_comm p a := by
    have eq := square x hX hY (SimplexCategory.δ a)
    change (GLCAmitsurCanonicalCosimplicial.canonical (B := B) X).map _ ≫ _ =
      _ ≫ (GLCAmitsurCanonicalCosimplicial.canonical (B := B) Y).map _ at eq
    rw [GLCAmitsurCanonicalCosimplicial.canonical_face,
      GLCAmitsurCanonicalCosimplicial.canonical_face] at eq
    exact congrArg (fun y => y.f m) eq
  action_comm p a := by
    have eq := (along_iff _ _ _ _).mp (hx.1 ⦋p⦌) a m m
    change _ ≫ diagonal (x.app ⦋p⦌) m m = diagonal (x.app ⦋p⦌) m m ≫ _ at eq
    rw [diagonal_apply, change_id] at eq
    exact eq

variable [Module.FaithfullyFlat A B]
def recovered (hx : coordinates x ∈ compatible U V) : X ⟶ Y where
  f m := componentEquiv.symm (piece x hX hY hx m)
  comm' := by intro i j _; simp [hX,hY]

theorem recovered_app (hx : coordinates x ∈ compatible U V) (i : SimplexCategory) :
    (fromBase B (recovered x hX hY hx)).app i = x.app i := by
  apply HomologicalComplex.hom_ext
  intro m
  exact read_component (piece x hX hY hx m) i.len

end
end GLCAmitsurBarPrism
