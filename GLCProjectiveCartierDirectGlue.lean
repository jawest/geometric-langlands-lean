import GLCProjectiveCartierDirectEdge
import GLCAffineCartierIntersection

/-! Push the restriction maps into one common overlap and take a
pullback of module sheaves on the glued line. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

section
variable {X Y Z : Scheme.{u}} (i : Y ⟶ Z) (j : X ⟶ Y) (l : X ⟶ Z) (w : j ≫ i = l)
  {M N : Y.Modules} {D E : X.Modules}
include w in
def bring (a : M ⟶ (push j).obj D) : (push i).obj M ⟶ (push l).obj D := by
  subst l
  exact (push i).map a

include w in
theorem bring_natural (a : M ⟶ (push j).obj D) (b : N ⟶ (push j).obj E)
    (f : M ⟶ N) (g : D ⟶ E) (h : f ≫ b = a ≫ (push j).map g) :
    (push i).map f ≫ bring i j l w b = bring i j l w a ≫ (push l).map g := by
  subst l
  exact (push i).map_comp f b |>.symm.trans
    ((congrArg ((push i).map) h).trans ((push i).map_comp _ _))
end

open CategoryTheory.Limits Polynomial TwoChart
open GLCAffineCartier.Geometry
variable {k : Type u} [Field k]
local notation "L₀" => LaurentPolynomial k
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))

private theorem shared :
    (j Side.infinity) ≫ (ι Side.infinity) = (j Side.zero) ≫ ι Side.zero := by
  let r := Spec.map (CommRingCat.ofHom (coordinatesIso k).toRingHom)
  have h₀ : r ≫ zeroMap k = j Side.zero := by
    unfold r zeroMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (coordinates_poly k)))
  have h₁ : r ≫ infinityMap k = j Side.infinity := by
    unfold r infinityMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (coordinates_inverted k)))
  rw [← h₀, ← h₁, Category.assoc, Category.assoc, (intersection k).w]

structure Data (k : Type u) [Field k] where
  chart : Frame k[X]
  common : Frame (LaurentPolynomial k)
  res : ∀ i : Side.{u}, chart.M →ₛₗ[(Forms.chartRing k i).toRingHom] common.M

namespace Data
variable (M : Data k)
local notation "l₀" => (j Side.zero) ≫ ι Side.zero

def restrict (i : Side.{u}) :
    M.chart.sheaf ⟶ (push (j i)).obj M.common.sheaf :=
  Frame.edge _ (U := M.chart) (T := M.common) (M.res i)

def boundary (i : Side.{u}) :
    (push (ι i)).obj M.chart.sheaf ⟶ (push (l₀)).obj M.common.sheaf :=
  bring _ _ _ (by cases i; exact rfl; exact shared) (M.restrict i)

def glued : (Z).Modules := pullback (M.boundary Side.zero) (M.boundary Side.infinity)

def proj : ∀ i : Side.{u}, M.glued ⟶ (push (ι i)).obj M.chart.sheaf
  | .zero => pullback.fst _ _
  | .infinity => pullback.snd _ _

theorem match_res :
    M.proj Side.zero ≫ M.boundary Side.zero = M.proj Side.infinity ≫ M.boundary Side.infinity :=
  pullback.condition

theorem ext {Y : (Z).Modules} {a b : Y ⟶ M.glued}
    (h : ∀ i, a ≫ M.proj i = b ≫ M.proj i) : a = b :=
  pullback.hom_ext (h Side.zero) (h Side.infinity)

end Data
end
end GLC1.ProjectiveLine.Cartier.Direct
