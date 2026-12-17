import GLCProjectiveRelativeTwist
import GLCProjectiveCartierTotalPower

/-! Absolute Frobenius by chart gluing, then relative Frobenius by the universal property of the base twist. Its expression on the split line fixes the field. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Relative
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open AlgebraicGeometry Polynomial TwoChart Sections
variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]
theorem exp_field : ExpChar k p := by
  letI := CharP.char_is_prime_of_pos k p
  infer_instance

theorem exp_poly : ExpChar k[X] p := by
  letI := CharP.char_is_prime_of_pos k p
  infer_instance

attribute [local instance] exp_field exp_poly

local notation "Z" => model k
local notation "A" => Spec (CommRingCat.of k[X])
local notation "S" => Spec (CommRingCat.of k)
local notation "ι" i => chartMap k i
local notation "P" => Global.power k p
local notation "F" => Spec.map (CommRingCat.ofHom (frobenius k p))
local notation "a₀" => Spec.map (CommRingCat.ofHom (frobenius k[X] p))
local notation "c₀" => coefficients k (frobenius k p)

theorem chart_factor (i : Side.{u}) :
    (ι i) ≫ P ≫ c₀ = a₀ ≫ (ι i) := by
  rw [← Category.assoc, Global.chart_power, Category.assoc, chart_coefficients,
    ← Category.assoc, ← Spec.map_comp]
  have e : (expand k p).toRingHom.comp (mapRingHom (frobenius k p)) =
      frobenius k[X] p := by
    apply RingHom.ext
    intro t
    change expand k p (t.map (frobenius k p)) = t ^ p
    rw [← map_expand, expand_char]
  exact congrArg (fun m => Spec.map m ≫ (ι i)) (CommRingCat.hom_ext e)

private theorem compatible (i j : Side.{u}) :
    pullback.fst (ι i) (ι j) ≫ a₀ ≫ (ι i) =
      pullback.snd _ _ ≫ a₀ ≫ (ι j) := by
  rw [← chart_factor, ← chart_factor, ← Category.assoc, pullback.condition, Category.assoc]

def absolute : Z ⟶ Z :=
  (cover k).glueMorphisms (fun i => a₀ ≫ (ι i)) (compatible k p)

theorem chart_absolute (i : Side.{u}) : (ι i) ≫ absolute k p = a₀ ≫ (ι i) :=
  (cover k).ι_glueMorphisms (fun i => a₀ ≫ (ι i)) (compatible k p) i

theorem factor : P ≫ c₀ = absolute k p := by
  apply (cover k).hom_ext
  intro i
  rw [cover_map, chart_absolute, chart_factor]

theorem absolute_base : absolute k p ≫ base k = base k ≫ F := by
  rw [← factor, Category.assoc, over_base, ← Category.assoc, Pushed.power_base]

abbrev twist := pullback (base k) F

def relative : Z ⟶ twist k p := pullback.lift _ _ (absolute_base k p)

def identify : Z ≅ twist k p := split k (frobenius k p)

theorem relative_eq : relative k p = P ≫ (identify k p).hom := by
  apply pullback.hom_ext
  · rw [relative, pullback.lift_fst, Category.assoc, identify, split_first, factor]
  · rw [relative, pullback.lift_snd, Category.assoc, identify, split_second, Pushed.power_base]

theorem split_relative : relative k p ≫ (identify k p).inv = P := by
  rw [relative_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem distinct (x : k) (hx : x ^ p ≠ x) : absolute k p ≠ P := by
  intro h
  have e := chart_absolute k p Side.zero
  rw [h, Global.chart_power, cancel_mono, Spec.map_inj] at e
  have q : expand k p (C x) = (C x) ^ p := CategoryTheory.congr_fun e (C x)
  rw [expand_C, ← map_pow] at q
  exact hx (C_injective q.symm)

end
end GLC1.ProjectiveLine.Cartier.Relative
