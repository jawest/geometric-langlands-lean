import GLCProjectiveKUnivFraction
import GLCProjectiveCartierDirect
import GLCProjectiveCohomologyOpen
import Mathlib.AlgebraicGeometry.Noetherian

/-! The split reduction on every open of the polynomial dual-number chart. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.AFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

def fiber (k : Type u) [Field k] := Spec.map (CommRingCat.ofHom (KUniversal.reduce k))

local notation "A" => DualNumber k[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k
open KUniversal (poly)
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap k[X] A))

theorem noetherian : NoetherianSpace T :=
  noetherianSpace_of_surjective (ι₀).base (ι₀).base.hom.continuous fun x =>
    ⟨(p).base x,KUniversal.samePoint k x⟩


def reduceOn (U : (T).Opens) : Γ(T,U) →+* Γ(R,ι₀ ⁻¹ᵁ U) := ((ι₀).app U).hom

def up (U : (T).Opens) : Γ(R,ι₀ ⁻¹ᵁ U) →+* Γ(T,U) :=
  ((p).appLE (ι₀ ⁻¹ᵁ U) U (by
    intro x hx
    change PrimeSpectrum.comap (KUniversal.reduce k)
      (PrimeSpectrum.comap (algebraMap k[X] A) x) ∈ U
    rwa [KUniversal.samePoint])).hom

theorem drop_poly (U : (T).Opens) (a : A) :
    reduceOn U (poly k U a) = GLCAffineCartier.Forms.poly (ι₀ ⁻¹ᵁ U) a.fst :=
  Cartier.Direct.pull_const (KUniversal.reduce k) U a

theorem split_poly (U : (T).Opens) (a : k[X]) :
    up U (GLCAffineCartier.Forms.poly (ι₀ ⁻¹ᵁ U) a) =
      poly k U (algebraMap k[X] A a) := by
  unfold up Scheme.Hom.appLE GLCAffineCartier.Forms.poly poly
  rw [CommRingCat.hom_comp, RingHom.comp_apply]
  have h := Cartier.Direct.pull_const (algebraMap k[X] A) (ι₀ ⁻¹ᵁ U) a
  refine (congrArg (fun z => ((T).presheaf.map _).hom z) h).trans ?_
  exact congrArg (fun u => u (algebraMap k[X] A a)) (StructureSheaf.toOpen_res A _ U _)

theorem drop_split (U : (T).Opens) (a : Γ(R,ι₀ ⁻¹ᵁ U)) : reduceOn U (up U a) = a := by
  obtain ⟨d,b,hd,h⟩ := GLCAffineCartier.Forms.fraction (ι₀ ⁻¹ᵁ U) a
  have H := congrArg (fun z => reduceOn U (up U z)) h
  dsimp only at H
  rw [map_mul, map_mul, split_poly, drop_poly, split_poly, drop_poly] at H
  exact hd.mul_right_cancel (H.trans h.symm)

def eps (U : (T).Opens) := poly k U (tiny 1)

theorem diff_poly (U : (T).Opens) (a : A) : poly k U a - up U (reduceOn U (poly k U a)) =
    eps U * poly k U (algebraMap k[X] A a.snd) := by
  rw [drop_poly, split_poly, eps, ← map_sub, ← map_mul]
  apply congrArg (poly k U)
  apply TrivSqZeroExt.ext
  · change a.fst - a.fst = 0 * _
    rw [sub_self, zero_mul]
  · change a.snd - 0 = (0 : k[X]) • (0 : k[X]) + MulOpposite.op a.snd • (1 : k[X])
    rw [sub_zero, zero_smul, zero_add]
    exact (one_mul _).symm

theorem kernel (U : (T).Opens) (a : Γ(T,U)) (ha : reduceOn U a = 0) : eps U ∣ a := by
  obtain ⟨s,b,hs,h⟩ := KUniversal.fraction k U a
  have hb : reduceOn U (poly k U b) = 0 := by rw [← h, map_mul, ha, zero_mul]
  have e := diff_poly U b
  rw [hb, map_zero, sub_zero] at e
  obtain ⟨t,ht⟩ : poly k U s ∣ poly k U (algebraMap k[X] A b.snd) := hs.dvd
  refine ⟨t, hs.mul_right_cancel ?_⟩
  rw [h, e, ht, mul_assoc, mul_comm (poly k U s) t]

end
end GLC1.ProjectiveLine.AFrame
