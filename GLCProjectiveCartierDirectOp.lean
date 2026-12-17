import GLCProjectiveCartierDirectIso

/-! Identify the transported map with the operator on regular functions
computed at every upstairs germ. Clearing a p-th power tests the equation
on arbitrary sections using just its value on numerators. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "A" => Spec (CommRingCat.of R)
local notation "F" => Spec.map (CommRingCat.ofHom φ)


theorem constant_smul (U : (A).Opens) (r : R) (x : Sec (target φ) U) :
    StructureSheaf.toOpen R U r • x = StructureSheaf.toOpen S (F ⁻¹ᵁ U) (φ r) *
      (show functions (F ⁻¹ᵁ U) from x) :=
  congrArg (fun t : functions (F ⁻¹ᵁ U) => t * (show functions (F ⁻¹ᵁ U) from x))
    (pull_const φ U r)

variable [IsPrincipalIdealRing R]
local notation "E" => directIso φ

def directMap (d : restricted φ →ₗ[R] restricted φ) : target φ ⟶ target φ :=
  (E).inv ≫ associated (V := ↥(restricted φ)) (B := ↥(restricted φ)) d ≫ (E).hom

theorem directMap_num (d : restricted φ →ₗ[R] restricted φ) (U : (A).Opens) (m : S) :
    (directMap φ d).val.app (op U) (StructureSheaf.toOpen S (F ⁻¹ᵁ U) m) =
      StructureSheaf.toOpen S (F ⁻¹ᵁ U) (d m) := by
  have h : (E).hom ≫ directMap φ d =
      associated (V := ↥(restricted φ)) (B := ↥(restricted φ)) d ≫ (E).hom := by
    rw [directMap, Iso.hom_inv_id_assoc]
  have hn : (associated (V := ↥(restricted φ)) (B := ↥(restricted φ)) d).val.app (op U)
      (numerator (restricted φ) U m) =
      numerator (restricted φ) U (d m) :=
    GLCAffineTildeMap.onSections_const (M := restricted φ) (N := restricted φ)
      d U m 1 (fun _ _ => Submonoid.one_mem _)
  rw [← directIso_num, ← directIso_num φ U (d m), ← hn]
  exact congrArg (fun a : tilde (restricted φ) ⟶ target φ =>
    a.val.app (op U) (numerator (restricted φ) U m)) h

variable {p : ℕ} [NeZero p] (D : Operator S p S)

omit [IsPrincipalIdealRing R] in
theorem derive_smul (U : (A).Opens) (r : R) (x : Sec (target φ) U) :
    derive D (F ⁻¹ᵁ U) (StructureSheaf.toOpen R U (r ^ p) • x) =
      StructureSheaf.toOpen R U (r ^ p) •
        (show Sec (target φ) U from derive D (F ⁻¹ᵁ U) x) := by
  rw [constant_smul, constant_smul, map_pow φ]
  apply Subtype.ext
  funext q
  let L := Localization.AtPrime q.1.asIdeal
  let a := algebraMap S L
  have h (t : L) : a (φ r ^ p) * t = φ r ^ p • t := (Algebra.smul_def _ _).symm
  let v := D.value q.1.asIdeal.primeCompl (Algebra.linearMap S L)
  change v (a (φ r ^ p) * (show L from x.val q)) = a (φ r ^ p) * v (x.val q)
  rw [h, h]
  exact D.smul _ _ _ _

theorem directMap_apply (d : restricted φ →ₗ[R] restricted φ)
    (hd : ∀ m : S, (show S from d m) = D.op m)
    (U : (A).Opens) (x : Sec (target φ) U) :
    (directMap φ d).val.app (op U) x = derive D (F ⁻¹ᵁ U) x := by
  obtain ⟨r, m, hu, h⟩ := scale φ U x
  have h' : StructureSheaf.toOpen R U (r ^ p) • x =
      StructureSheaf.toOpen S (F ⁻¹ᵁ U) (φ (r ^ (p - 1)) * m) := by
    have he : r ^ p = r ^ (p - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos p)]
    rw [he, map_mul, mul_smul, h, constant_smul, map_mul]
  have hp : IsUnit (StructureSheaf.toOpen R U (r ^ p)) := by rw [map_pow]; exact hu.pow _
  apply hp.smul_left_cancel.mp
  rw [← ((directMap φ d).val.app (op U)).hom.map_smul, ← derive_smul,
    h', directMap_num, derive_toOpen]
  exact congrArg (fun m : S => StructureSheaf.toOpen S (F ⁻¹ᵁ U) m) (hd _)

end
end GLC1.ProjectiveLine.Cartier.Direct
