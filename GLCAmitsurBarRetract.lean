import GLCAmitsurBarScalarClass

/-! Strict tracks as boundaries of the stage-semilinear two-skeleton. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarRetract
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurCanonicalTracks GLCAmitsurBarScalar GLCAmitsurCanonicalFunctor
  GLCAmitsurCanonicalCosimplicial GLCAmitsurNaturalityCell GLCAmitsurCanonicalDiagram
  GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Complex A}

abbrev diagramOf (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) :=
  (cosimplicialFunctor (B := B)).obj X

def stationaryFamily {D E : SimplexCategory ⥤ Complex A} (f : D ⟶ E) : Family D E where
  app := f.app
  squares := {
    path := fun a => Homotopy.ofEq (f.naturality a)
    unit := by intros; rfl }
  binary := {
    face := fun a b => {
      hom := 0
      zero := by intros; rfl
      comm := by
        intro q
        rw [paste_hom]
        simp } }
  left := by intros; rfl
  right := by intros; rfl

variable (B) (f : X ⟶ Y)

abbrev fromBase : Family (diagramOf B X) (diagramOf B Y) :=
  stationaryFamily (cosimplicialMap f)

theorem fromBase_mem : coordinates (fromBase B f) ∈
    compatible (tensorActions B X) (tensorActions B Y) := by
  refine ⟨?_, fun _ _ _ => Submodule.zero_mem _, fun _ _ _ _ _ => Submodule.zero_mem _⟩
  intro i
  rw [along_iff]
  intro a m n
  change _ ≫ diagonal ((cosimplicialMap (B := B) f).app i) m n =
    diagonal ((cosimplicialMap (B := B) f).app i) m n ≫ _
  by_cases h : m = n
  · subst n
    rw [diagonal_apply, change_id]
    exact congrArg (fun z => z.f m) ((canonicalMap (B := B) f).action_comm i.len a)
  · simp [diagonal,h]

abbrev target (B : Type u) [CommRing B] [Algebra A B] (X Y : Complex A) :=
  scalarBar (tensorActions B X) (tensorActions B Y)

def send : (target B X Y).homology 0 :=
  scalarClass _ _ (fromBase B f) (fromBase_mem B f)

variable {B f} {g : X ⟶ Y}
variable (t : Track (canonicalMap (B := B) f) (canonicalMap (B := B) g))

def trackEntry : layer (tensorActions B X) (tensorActions B Y) (-1) :=
  ⟨⟨(fun i => (t.stage i.len).hom, 0, 0), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i m n h
      exact (t.stage i.len).zero m n (show n+1 ≠ m by omega)
    · intro i j a m n h; rfl
    · intro i j k a b m n h; rfl
    all_goals intros; rfl⟩, by
    refine ⟨?_, fun _ _ _ => Submodule.zero_mem _, fun _ _ _ _ _ => Submodule.zero_mem _⟩
    intro i
    rw [along_iff]
    intro a m n
    rw [change_id]
    exact t.action_comm i.len a m n⟩

theorem track_vertical {P Q : Complex A} {a b : P ⟶ Q} (h : Homotopy a b) :
    vertical true h.hom = diagonal a - diagonal b := by
  funext m n
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases e : m = n
  · subst n
    rw [diagonal_apply, diagonal_apply]
    have z := h.comm m
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel m (m+1) from rfl), prevD_nat] at z
    rw [z, add_sub_cancel_right, add_comm]
    rfl
  · have hs : Supported (-1) h.hom := by
      intro i j u
      exact h.zero _ _ (show j+1 ≠ i by omega)
    rw [vert_support true hs m n (by omega)]
    simp [diagonal,e]

variable [Module.FaithfullyFlat A B]

theorem track_delta :
    differential (tensorActions B X) (tensorActions B Y) (-1) (trackEntry t) =
    scalarPack _ _ (fromBase B f) (fromBase_mem B f) -
    scalarPack _ _ (fromBase B g) (fromBase_mem B g) := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    exact track_vertical (t.stage i.len)
  · funext i j a
    change hZero (diagramOf B X) (diagramOf B Y) (fun i => (t.stage i.len).hom)
      i j a - vertical false 0 = 0 - 0
    rw [map_zero, sub_zero, sub_self]
    unfold hZero
    apply sub_eq_zero.mpr
    funext m n
    exact track_naturality t a m n
  · funext i j k a b
    change vertical true 0 - hOne (diagramOf B X) (diagramOf B Y) 0 i j k a b = 0 - 0
    simp [hOne]

include t in
theorem send_eq : send B f = send B g :=
  (scalar_eq _ _ _ (fromBase_mem B f) _ (fromBase_mem B g)).mpr ⟨trackEntry t, track_delta t⟩

end
end GLCAmitsurBarRetract
