import GLCProjectiveCartierTotalContraction
import GLCProjectiveCartierTotalTwists

/-! Change the glued function and logarithmic presentations to the actual twists, with identity chart maps. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open GLCSchemeModulePullback Direct
local notation "O" => downstairs k 1
local notation "Ω" => downstairs k X
local notation "T" z => PowerSum.modeAt k z

private theorem coefficient (i : Side.{u}) (x : k[X]) :
    Forms.chartRing k i x * LaurentPolynomial.T (PowerSum.edgeDegree 0 i) =
      Forms.chartRing k i (x * 1) := by
  have h : PowerSum.edgeDegree 0 i = 0 := by cases i <;> rfl
  rw [h, LaurentPolynomial.T_zero, mul_one, mul_one]

def trivialize : Data.Arrow O (T 0) where
  poly _ := LinearMap.id
  laurent := LinearMap.id
  compat i x := coefficient k i x

def unframe : Data.Arrow (T 0) O where
  poly _ := LinearMap.id
  laurent := LinearMap.id
  compat i x := (coefficient k i x).symm

def functionLine : (O).glued ≅ Equalizer.sheaf k 0 :=
  let e : (O).glued ≅ (T 0).glued :=
    ⟨(trivialize k).globalMap, (unframe k).globalMap,
      Data.Arrow.comp_id _ _ (fun _ _ => rfl), Data.Arrow.comp_id _ _ (fun _ _ => rfl)⟩
  e ≪≫ (PowerSum.twistIso k 0 le_rfl).symm

def proj (z : ℤ) (i : Side.{u}) : Equalizer.sheaf k z ⟶ Equalizer.chartPush k i :=
  match i with
  | .zero => Equalizer.left k z
  | .infinity => Equalizer.right k z

private theorem twist_proj (z : ℤ) (hz : z ≤ 0) (i : Side.{u}) :
    (PowerSum.twistIso k z hz).inv ≫ proj k z i = (T z).proj i := by
  cases i
  · exact IsPullback.isoPullback_inv_fst _
  · exact IsPullback.isoPullback_inv_snd _

private theorem fixed (t : k[X]) (z : ℤ) (hz : z ≤ 0)
    (a : Data.Arrow (downstairs k t) (T z)) (i : Side.{u})
    (hi : ∀ x : k[X], a.poly i x = x) :
    (a.globalMap ≫ (PowerSum.twistIso k z hz).inv) ≫ proj k z i =
      (downstairs k t).proj i := by
  have h : a.localMap i = 𝟙 (Twist.chartLine k) := by
    apply Frame.ext (U := (ordinary k[X]))
    intro x
    refine (Frame.arrow_section (U := (downstairs k t).chart) (V := (T z).chart)
      (a.poly i) x).trans ?_
    exact congrArg (ordinary k[X]).sectionOf (hi x)
  rw [Category.assoc, twist_proj, Data.Arrow.proj_map, h]
  rfl

theorem function_proj (i : Side.{u}) :
    (functionLine k).hom ≫ proj k 0 i = (O).proj i :=
  fixed k 1 0 le_rfl (trivialize k) i (fun _ => rfl)

theorem form_proj (i : Side.{u}) :
    (FormSum.signedLine k).hom ≫ proj k (-2) i = (Ω).proj i :=
  fixed k X (-2) (by decide) (FormSum.fromLog k) i (fun _ => rfl)

end
end GLC1.ProjectiveLine.Cartier.Pushed
