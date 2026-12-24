import GLCAmitsurBarRetract
import GLCAmitsurBarVertex

/-! The strict homotopy quotient is a linear retract of the semilinear H⁰
given a splitting of the faithfully flat cover. -/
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

local notation "U" => tensorActions B X
local notation "V" => tensorActions B Y
variable (B X Y)

/-- Inclusion at cycle level, before any quotient. -/
def sectionCycle : (X ⟶ Y) →ₗ[A] Z U V where
  toFun f := scalarCycle U V (fromBase B f) (fromBase_mem B f)
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i m n
      change diagonal ((cosimplicialMap (B := B) (f+g)).app i) m n =
        diagonal ((cosimplicialMap (B := B) f).app i) m n +
        diagonal ((cosimplicialMap (B := B) g).app i) m n
      by_cases h : m = n
      · subst n
        rw [diagonal_apply, diagonal_apply, diagonal_apply]
        let F := tensorFunctor (scalarObj (A := A) (B := B) i.len)
        change F.map ((f+g).f m) = F.map (f.f m) + F.map (g.f m)
        rw [HomologicalComplex.add_f_apply, Functor.map_add]
      · simp [diagonal,h]
    · change (0 : Arrows (diagramOf B X) (diagramOf B Y)) = 0 + 0
      rw [add_zero]
    · change (0 : Pairs (diagramOf B X) (diagramOf B Y)) = 0 + 0
      rw [add_zero]
  map_smul' a f := by
    rw [RingHom.id_apply]
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i m n
      change diagonal ((cosimplicialMap (B := B) (a • f)).app i) m n =
        a • diagonal ((cosimplicialMap (B := B) f).app i) m n
      by_cases h : m = n
      · subst n
        rw [diagonal_apply, diagonal_apply]
        apply ModuleCat.hom_ext
        exact LinearMap.lTensor_smul (scalarObj (A := A) (B := B) i.len) a (f.f m).hom
      · simp [diagonal,h]
    · change (0 : Arrows (diagramOf B X) (diagramOf B Y)) = a • 0
      rw [smul_zero]
    · change (0 : Pairs (diagramOf B X) (diagramOf B Y)) = a • 0
      rw [smul_zero]

def sectionHom : (X ⟶ Y) →ₗ[A] (target B X Y).homology 0 :=
  (hIso (target B X Y)).inv.hom.comp
    (((segment (target B X Y)).moduleCatHomologyπ).hom.comp (sectionCycle B X Y))

variable [Module.FaithfullyFlat A B]

theorem kills_null : nulls X Y ≤ LinearMap.ker (sectionHom B X Y) := by
  rintro f ⟨h⟩
  rw [LinearMap.mem_ker, ← (sectionHom B X Y).map_zero]
  exact send_eq (lift (B := B) h)

def sectionQ : Base X Y →ₗ[A] (target B X Y).homology 0 :=
  (nulls X Y).liftQ (sectionHom B X Y) (kills_null B X Y)

variable {B X Y} (e : B →ₐ[A] A)

theorem section_mk (f : X ⟶ Y) : sectionQ B X Y ((nulls X Y).mkQ f) = send B f := rfl

omit [Module.FaithfullyFlat A B] in
theorem read_send (f : X ⟶ Y) : read X Y e (send B f) = (nulls X Y).mkQ f := by
  unfold send
  rw [read_class]
  exact congrArg (nulls X Y).mkQ (read_map e f)

theorem retraction : Function.LeftInverse (read X Y e) (sectionQ B X Y) := by
  intro z
  obtain ⟨f,rfl⟩ := (nulls X Y).mkQ_surjective z
  rw [section_mk, read_send]

include e in
theorem faithful : Function.Injective (sectionQ B X Y) := (retraction e).injective

include e in
theorem strict_iff (f g : X ⟶ Y) : send B f = send B g ↔
    Nonempty (Track (canonicalMap (B := B) f) (canonicalMap (B := B) g)) := by
  constructor
  · intro h
    have k := congrArg (read X Y e) h
    rw [read_send, read_send, base_eq] at k
    exact k.map (lift (B := B))
  · rintro ⟨t⟩
    exact send_eq t

end
end GLCAmitsurBarRetract
