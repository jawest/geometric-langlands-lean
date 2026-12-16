import GLCAffineCartierUniversalLine

/-!
# Universal property of the glued Cartier form line

On a chart subopen the differential of its coordinate freely generates
the sections of the form line. Factor a relative derivation through that
generator. Agreement on all differentials forces the two factorizations
to coincide on subopens, independently of the chart choice.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Forms
open Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable {k : Type u} [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "Z" => model k
local notation "Ω₀" => omega k
local notation "D" => universalD k p

section
variable (s : Side.{u}) (U : (model k).Opens) (hu : U ≤ (chartMap k s).opensRange)
local notation "j" => chartMap k s

def ringChart (hu : U ≤ (j).opensRange) : Γ(Z, U) ≃+* Γ(line k, j ⁻¹ᵁ U) := by
  letI := (j).isIso_app U hu
  exact RingEquiv.ofBijective ((j).app U).hom (ConcreteCategory.bijective_of_isIso _)

def parameter (hu : U ≤ (j).opensRange) : k[X] →+* Γ(Z, U) :=
  (ringChart s U hu).symm.toRingHom.comp (poly (j ⁻¹ᵁ U))

theorem parameter_chart (b : k[X]) :
    (j).app U (parameter s U hu b) = poly (j ⁻¹ᵁ U) b :=
  (ringChart s U hu).apply_symm_apply _

theorem chart_fraction (a : Γ(Z, U)) :
    ∃ t b : k[X], IsUnit (parameter s U hu t) ∧ a * parameter s U hu t = parameter s U hu b := by
  let e := ringChart s U hu
  obtain ⟨t, b, ht, hb⟩ := fraction (j ⁻¹ᵁ U) (e a)
  refine ⟨t, b, ht.map e.symm, ?_⟩
  apply e.injective
  change e (a * e.symm _) = e (e.symm _)
  rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
  exact hb

theorem coordinate_read :
    read k s U ((D).app U (parameter s U hu X)) = 1 := by
  change read k s U ((differential k p).app U _) = 1
  rw [read_d, parameter_chart]
  have h := derive_toOpen (scalar k p) (j ⁻¹ᵁ U) X
  rw [show (scalar k p).op X = 1 from derivative_X, map_one] at h
  exact h

theorem free_coordinate :
    Function.Bijective (fun a : Γ(Z, U) => a • (D).app U (parameter s U hu X)) := by
  have hr : Function.Bijective (read k s U) := projection_bijective k s U hu
  have e (a : Γ(Z, U)) :
      read k s U (a • (D).app U (parameter s U hu X)) = ringChart s U hu a := by
    rw [read_smul, coordinate_read, mul_one]
    rfl
  constructor
  · intro a b h
    apply (ringChart s U hu).injective
    dsimp only at h
    rw [← e, ← e, h]
  · intro x
    obtain ⟨a, ha⟩ := (ringChart s U hu).surjective (read k s U x)
    exact ⟨a, hr.1 ((e a).trans ha)⟩

end

theorem generator (U : (Z).Opens) (hu : (atlas k).small U) (x : Sec Ω₀ U) :
    ∃ a f : Γ(Z, U), a • (D).app U f = x := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨a, ha⟩ := (free_coordinate p s U hs).2 x
  exact ⟨a, parameter s U hs X, ha⟩

variable {N : (model k).Modules} (δ : Relative k N)

theorem local_factor (U : (Z).Opens) (hu : (atlas k).small U) :
    ∃ l : Sec Ω₀ U →ₗ[Γ(Z, U)] Sec N U, ∀ a, l ((D).app U a) = δ.app U a := by
  obtain ⟨s, hs⟩ := hu
  let t := parameter s U hs
  let e : Γ(Z, U) ≃ₗ[Γ(Z, U)] Sec Ω₀ U :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ ((D).app U (t X)))
      (free_coordinate p s U hs)
  let l := (LinearMap.toSpanSingleton _ _ (δ.app U (t X))).comp e.symm.toLinearMap
  have hx : l ((D).app U (t X)) = δ.app U (t X) := by
    have he : e 1 = (D).app U (t X) := one_smul _ _
    rw [← he]
    change e.symm (e 1) • δ.app U (t X) = _
    rw [e.symm_apply_apply, one_smul]
  have hr : Rule (RingHom.id Γ(Z, U)) (fun a => l ((D).app U a)) := by
    constructor
    · intro a b
      dsimp only
      rw [map_add, map_add]
    · intro a b
      dsimp only
      rw [(D).mul, map_add, map_smul, map_smul]
      rfl
  have hc (c : k) : l ((D).app U (t (C c))) = δ.app U (t (C c)) := by
    have h := parameter_chart s U hs (C c)
    exact (congrArg l ((D).constant s U hs _ c h)).trans
      ((map_zero l).trans (δ.constant s U hs _ c h).symm)
  exact ⟨l, fraction_ext t (chart_fraction s U hs) (RingHom.id Γ(Z, U)) _ _ hr
    ⟨map_add _, δ.mul U⟩ hc hx⟩

/-- Every relative derivation into any sheaf of modules factors uniquely
through the differential of the glued scalar form line. -/
theorem universal : ∃! u : omega k ⟶ N, ∀ U a,
    u.val.app (op U) ((D).app U a) = δ.app U a := by
  choose L hL using local_factor p δ
  have nat {U V : (Z).Opens} (i : V ⟶ U) (hu : (atlas k).small U) (hv : (atlas k).small V)
      (x : Sec Ω₀ U) : N.val.map i.op (L U hu x) = L V hv ((Ω₀).val.map i.op x) := by
    obtain ⟨a, f, rfl⟩ := generator p U hu x
    rw [map_smul, hL, N.val.map_smul, (Ω₀).val.map_smul, ← (D).res, ← δ.res, map_smul, hL]
  let m := (atlas k).morphism L nat
  have hm (U : (Z).Opens) (a : Γ(Z, U)) : m.val.app (op U) ((D).app U a) = δ.app U a := by
    apply (atlas k).detect (N := N) (U := U)
    intro V i hv
    rw [← PresheafOfModules.naturality_apply, ← (D).res, ← δ.res]
    exact ((atlas k).on_patch L nat V hv _).trans (hL V hv _)
  refine ⟨m, hm, ?_⟩
  intro n hn
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change n.val.app (op U) x = m.val.app (op U) x
  apply (atlas k).detect (N := N) (U := U)
  intro V i hv
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  obtain ⟨a, f, h⟩ := generator p V hv ((Ω₀).val.map i.op x)
  rw [← h, map_smul, map_smul, hn, hm]

end
end GLCAffineCartier.Forms
