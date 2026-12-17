import GLCProjectiveCartierDirectOp

/-! Transport the two universal cones to actual direct images. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open CategoryTheory.Limits

section
variable {C : Type*} [Category C] [HasZeroMorphisms C] {M N L : C} (e : M ≅ N)
  {d : M ⟶ M}

private def carryKernel {i : L ⟶ M} {w : i ≫ d = 0} (h : IsLimit (KernelFork.ofι i w)) :
    IsLimit (KernelFork.ofι (i ≫ e.hom)
      (show (i ≫ e.hom) ≫ (e.inv ≫ d ≫ e.hom) = 0 by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, w, zero_comp])) :=
  Fork.IsLimit.mk' _ fun s => by
    have a := s.condition
    rw [comp_zero] at a
    change s.ι ≫ e.inv ≫ d ≫ e.hom = 0 at a
    have b : (s.ι ≫ e.inv) ≫ d = 0 := by
      apply (cancel_mono e.hom).mp
      rw [Category.assoc, Category.assoc, a, zero_comp]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' h _ b
    change l ≫ i = _ at hl
    refine ⟨l, ?_, ?_⟩
    · change l ≫ i ≫ e.hom = _
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using congrArg (· ≫ e.hom) hl
    · intro m hm
      apply Fork.IsLimit.hom_ext h
      change m ≫ i = l ≫ i
      change m ≫ i ≫ e.hom = _ at hm
      rw [hl]
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using congrArg (· ≫ e.inv) hm

private def carryCokernel {q : M ⟶ L} {w : d ≫ q = 0} (h : IsColimit (CokernelCofork.ofπ q w)) :
    IsColimit (CokernelCofork.ofπ (e.inv ≫ q)
      (show (e.inv ≫ d ≫ e.hom) ≫ (e.inv ≫ q) = 0 by
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, w, comp_zero])) :=
  Cofork.IsColimit.mk' _ fun s => by
    have a := s.condition
    rw [zero_comp] at a
    change (e.inv ≫ d ≫ e.hom) ≫ s.π = 0 at a
    have b : d ≫ e.hom ≫ s.π = 0 := by
      apply (cancel_epi e.inv).mp
      simpa only [Category.assoc, comp_zero] using a
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' h _ b
    change q ≫ l = _ at hl
    refine ⟨l, ?_, ?_⟩
    · change (e.inv ≫ q) ≫ l = _
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using congrArg (e.inv ≫ ·) hl
    · intro m hm
      apply Cofork.IsColimit.hom_ext h
      change q ≫ m = q ≫ l
      change (e.inv ≫ q) ≫ m = _ at hm
      rw [hl]
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using congrArg (e.hom ≫ ·) hm

end

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  [IsPrincipalIdealRing R] {d : restricted φ →ₗ[R] restricted φ} (s : Split d R)

def inclusion : tilde (ModuleCat.of R R) ⟶ target φ :=
  associated s.i₀ ≫ (directIso φ).hom

def cartier : target φ ⟶ tilde (ModuleCat.of R R) :=
  (directIso φ).inv ≫ associated (V := ↥(restricted φ)) s.c₁

def kernel : IsLimit (KernelFork.ofι (inclusion φ s)
    (show inclusion φ s ≫ directMap φ d = 0 by
      unfold inclusion directMap
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, associated_closed, zero_comp])) :=
  carryKernel (directIso φ) (associatedKernel s)

def cokernel : IsColimit (CokernelCofork.ofπ (cartier φ s)
    (show directMap φ d ≫ cartier φ s = 0 by
      unfold cartier directMap
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, associated_kills, comp_zero])) :=
  carryCokernel (directIso φ) (associatedCokernel s)

end
end GLC1.ProjectiveLine.Cartier.Direct
