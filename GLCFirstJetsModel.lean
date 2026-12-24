import GLCCurveHorizontalGlue

open TensorProduct KaehlerDifferential
open GLCCurveConnectionGlue
namespace GLCJet
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

variable (k A M : Type u) [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M]

/-- Additive first-jet model with the twisted A-action. No comparison to a
separately constructed principal-parts sheaf is claimed here. -/
def Jet := M × (Ω[A⁄k] ⊗[A] M)
local notation "J" => Jet k A M
local notation "W" => Ω[A⁄k]

instance : AddCommGroup J := inferInstanceAs (AddCommGroup (M × (W ⊗[A] M)))

def value (z : J) : M := z.1
def form (z : J) : W ⊗[A] M := z.2
def mk (m : M) (ω : W ⊗[A] M) : J := (m, ω)

instance : Module A J where
  smul a z := (a • z.1, a • z.2 + D k A a ⊗ₜ[A] z.1)
  one_smul z := by
    apply Prod.ext
    · exact one_smul A z.1
    · change (1 : A) • z.2 + D k A 1 ⊗ₜ[A] z.1 = z.2
      simp
  mul_smul a b z := by
    apply Prod.ext
    · exact mul_smul a b z.1
    · change (a*b) • z.2 + D k A (a*b) ⊗ₜ[A] z.1 =
        a • (b • z.2 + D k A b ⊗ₜ[A] z.1) + D k A a ⊗ₜ[A] (b • z.1)
      rw [Derivation.leibniz, add_tmul, mul_smul, smul_add, tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', add_assoc]
  smul_add a x y := by
    apply Prod.ext
    · exact smul_add a x.1 y.1
    · change a • (x.2 + y.2) + D k A a ⊗ₜ[A] (x.1 + y.1) =
        a • x.2 + D k A a ⊗ₜ[A] x.1 + (a • y.2 + D k A a ⊗ₜ[A] y.1)
      rw [smul_add, tmul_add, add_add_add_comm]
  smul_zero a := by
    apply Prod.ext
    · exact smul_zero a
    · change a • (0 : W ⊗[A] M) + D k A a ⊗ₜ[A] (0 : M) = 0
      simp
  add_smul a b z := by
    apply Prod.ext
    · exact add_smul a b z.1
    · change (a+b) • z.2 + D k A (a+b) ⊗ₜ[A] z.1 =
        a • z.2 + D k A a ⊗ₜ[A] z.1 + (b • z.2 + D k A b ⊗ₜ[A] z.1)
      rw [map_add, add_smul, add_tmul, add_add_add_comm]
  zero_smul z := by
    apply Prod.ext
    · exact zero_smul A z.1
    · change (0 : A) • z.2 + D k A 0 ⊗ₜ[A] z.1 = 0
      simp

def projection : J →ₗ[A] M where
  toFun := value k A M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inclusion : (W ⊗[A] M) →ₗ[A] J where
  toFun ω := mk k A M 0 ω
  map_add' ω η := by
    apply Prod.ext
    · exact zero_add (0 : M) |>.symm
    · rfl
  map_smul' a ω := by
    apply Prod.ext
    · exact (smul_zero a).symm
    · change a • ω = a • ω + D k A a ⊗ₜ[A] (0 : M)
      simp

theorem projection_inclusion :
    (projection k A M).comp (inclusion k A M) = 0 := rfl

theorem kernel_projection :
    LinearMap.ker (projection k A M) = LinearMap.range (inclusion k A M) := by
  ext z
  constructor
  · intro h
    refine ⟨z.2, ?_⟩
    apply Prod.ext
    · exact (LinearMap.mem_ker.mp h).symm
    · rfl
  · rintro ⟨ω,rfl⟩
    rfl

def Connections := {C : M →+ (W ⊗[A] M) // Leibniz k A M C}
def Splittings := {σ : M →ₗ[A] J // (projection k A M).comp σ = LinearMap.id}

def splitOfConnection (C : Connections k A M) : Splittings k A M :=
  ⟨{
    toFun := fun m => mk k A M m (C.val m)
    map_add' := by
      intro m n
      apply Prod.ext
      · rfl
      · exact map_add C.val m n
    map_smul' := by
      intro a m
      apply Prod.ext
      · rfl
      · exact C.property a m },
    rfl⟩

def connectionOfSplit (σ : Splittings k A M) : Connections k A M := by
  have h (m : M) : (σ.val m).1 = m := LinearMap.congr_fun σ.property m
  refine ⟨{
    toFun := fun m => (σ.val m).2
    map_zero' := congrArg Prod.snd (map_zero σ.val)
    map_add' := fun m n => congrArg Prod.snd (map_add σ.val m n) }, ?_⟩
  intro a m
  change (σ.val (a • m)).2 = a • (σ.val m).2 + D k A a ⊗ₜ[A] m
  rw [map_smul]
  change a • (σ.val m).2 + D k A a ⊗ₜ[A] (σ.val m).1 = _
  rw [h]

def connectionEquivSplittings : Connections k A M ≃ Splittings k A M where
  toFun := splitOfConnection k A M
  invFun := connectionOfSplit k A M
  left_inv C := Subtype.ext rfl
  right_inv σ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro m
    apply Prod.ext
    · exact (LinearMap.congr_fun σ.property m).symm
    · rfl

theorem projection_surjective : Function.Surjective (projection k A M) :=
  fun m => ⟨mk k A M m 0, rfl⟩

theorem inclusion_injective : Function.Injective (inclusion k A M) := by
  intro a b h
  exact congrArg (form k A M) h

variable {M} {N : Type u} [AddCommGroup N] [Module A N]

def mapJet (f : M →ₗ[A] N) : Jet k A M →ₗ[A] Jet k A N where
  toFun z := mk k A N (f z.1) (f.lTensor (Ω[A⁄k]) z.2)
  map_add' z w := by
    apply Prod.ext
    · exact map_add f z.1 w.1
    · exact map_add _ z.2 w.2
  map_smul' a z := by
    apply Prod.ext
    · exact map_smul f a z.1
    · change f.lTensor (Ω[A⁄k]) (a • z.2 + D k A a ⊗ₜ[A] z.1) =
        a • f.lTensor (Ω[A⁄k]) z.2 + D k A a ⊗ₜ[A] f z.1
      rw [map_add, map_smul, LinearMap.lTensor_tmul]

theorem splitting_square_iff (C : Connections k A M) (H : Connections k A N) (f : M →ₗ[A] N) :
    Horizontal C.val H.val f ↔
      (mapJet k A f).comp (splitOfConnection k A M C).val =
        (splitOfConnection k A N H).val.comp f := by
  constructor
  · intro hf
    apply LinearMap.ext
    intro m
    apply Prod.ext
    · rfl
    · exact (hf m).symm
  · intro hs m
    exact (congrArg (form k A N) (LinearMap.congr_fun hs m)).symm

end
end GLCJet
