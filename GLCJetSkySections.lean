import GLCJetSkyGerm
import Mathlib.AlgebraicGeometry.IdealSheaf
namespace GLCJet.Sky
open DualNumber GLCJet.Incidence GLCJet.Upper
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
variable [CharZero k]
abbrev ambient := pullback (moment k) (Infiber.upperMap k)
local notation "F" => ambient k

abbrev atoms (U : (ambient k).Opens) := ↥(_root_.nilradical Γ(F,U))

def readAt (U : (ambient k).Opens) (hu : vertex k ∈ U) : Γ(F,U) →+* D :=
  (probe k).comp ((ambient k).presheaf.germ U (vertex k) hu).hom

def scalarAt (U : (ambient k).Opens) (hu : vertex k ∈ U) : Γ(F,U) →+* k :=
  (Incidence.reduce k).comp (readAt k U hu)

theorem nil_ext (U : (ambient k).Opens) (x : atoms k U)
    (h : ∀ hu : vertex k ∈ U, readAt k U hu x = 0) : (x : Γ(F,U)) = 0 := by
  apply TopCat.Presheaf.section_ext (ambient k).sheaf U
  intro z hz
  change (ambient k).presheaf.germ U z hz x.val = (ambient k).presheaf.germ U z hz 0
  rw [map_zero]
  have hn : IsNilpotent ((ambient k).presheaf.germ U z hz x.val) :=
    (mem_nilradical.mp x.property).map _
  by_cases e : z = vertex k
  · subst z
    exact probe_detect k _ hn (h hz)
  exact away k z e _ hn

theorem missing (U : (ambient k).Opens) (h : vertex k ∉ U) : Subsingleton (atoms k U) := by
  have z (x : atoms k U) : x = 0 := Subtype.ext (nil_ext k U x (fun hu => (h hu).elim))
  exact ⟨fun x y => (z x).trans (z y).symm⟩

def value (U : (ambient k).Opens) (hu : vertex k ∈ U) : atoms k U →+ k where
  toFun x := TrivSqZeroExt.snd (readAt k U hu x.val)
  map_zero' := by change TrivSqZeroExt.snd (readAt k U hu 0) = 0; rw [map_zero]; rfl
  map_add' x y := by
    change TrivSqZeroExt.snd (readAt k U hu (x.val + y.val)) = _
    rw [map_add]
    rfl

theorem val_zero (U : (ambient k).Opens) (hu : vertex k ∈ U) (x : atoms k U) :
    TrivSqZeroExt.fst (readAt k U hu x.val) = 0 :=
  ((mem_nilradical.mp x.property).map (scalarAt k U hu)).eq_zero

theorem val_mul (U : (ambient k).Opens) (hu : vertex k ∈ U) (a : Γ(F,U)) (x : atoms k U) :
    value k U hu (a • x) = scalarAt k U hu a * value k U hu x := by
  change TrivSqZeroExt.snd (readAt k U hu (a * x.val)) = _
  rw [map_mul,DualNumber.snd_mul,val_zero,mul_zero,add_zero]
  rfl

theorem square_zero (U : (ambient k).Opens) (x y : atoms k U) : x.val * y.val = 0 := by
  apply nil_ext k U (x.val • y)
  intro hu
  change readAt k U hu (x.val * y.val) = 0
  rw [map_mul]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul,val_zero,zero_mul]; rfl
  · rw [DualNumber.snd_mul,val_zero,val_zero,zero_mul,mul_zero,zero_add]; rfl

def write (U : (ambient k).Opens) (a : k) : atoms k U :=
  ⟨(ambient k).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
    (baseScalars k (TrivSqZeroExt.inr a)), mem_nilradical.mpr
      (((show IsNilpotent (TrivSqZeroExt.inr a : D) from
        ⟨2,by rw [sq,TrivSqZeroExt.inr_mul_inr]⟩).map (baseScalars k)).map _)⟩

theorem val_write (U : (ambient k).Opens) (hu : vertex k ∈ U) (a : k) :
    value k U hu (write k U a) = a := by
  change TrivSqZeroExt.snd (probe k ((ambient k).presheaf.germ U (vertex k) hu
    ((ambient k).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (baseScalars k _)))) = a
  rw [← CommRingCat.comp_apply,TopCat.Presheaf.germ_res,probe_base]
  rfl

def identify (U : (ambient k).Opens) (hu : vertex k ∈ U) : atoms k U ≃+ k :=
  AddEquiv.ofBijective (value k U hu) (by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,fun a => ⟨write k U a,val_write k U hu a⟩⟩
    intro x hx
    apply Subtype.ext
    exact nil_ext k U x (fun hu' => TrivSqZeroExt.ext (val_zero k U hu' x) hx))

end
end GLCJet.Sky
