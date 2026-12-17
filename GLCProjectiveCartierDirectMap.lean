import GLCProjectiveCartierDirectGlue

/-! Compatible linear maps on the two affine charts give actual morphisms
of the pullback sheaves. Equations between these maps can be checked
before gluing on the polynomial modules. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open CategoryTheory.Limits Polynomial TwoChart
variable {k : Type u} [Field k]
local notation "L₀" => LaurentPolynomial k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero

namespace Data
variable {M N T : Data k}

structure Arrow (M N : Data k) where
  poly : Side.{u} → M.chart.M →ₗ[k[X]] N.chart.M
  laurent : M.common.M →ₗ[L₀] N.common.M
  compat : ∀ i x, N.res i (poly i x) = laurent (M.res i x)

namespace Arrow
variable (a : Arrow M N)

def localMap (i : Side.{u}) : M.chart.sheaf ⟶ N.chart.sheaf :=
  Frame.arrow (U := M.chart) (V := N.chart) (a.poly i)

def commonMap : M.common.sheaf ⟶ N.common.sheaf :=
  Frame.arrow (U := M.common) (V := N.common) a.laurent

theorem edge_square (i : Side.{u}) :
    a.localMap i ≫ N.restrict i = M.restrict i ≫ (push (j i)).map a.commonMap :=
  Frame.square _ (U := M.chart) (V := N.chart) (T := M.common) (T' := N.common)
    _ _ _ _ (a.compat i)

theorem square (i : Side.{u}) :
    (push (ι i)).map (a.localMap i) ≫ N.boundary i =
      M.boundary i ≫ (push (l₀)).map a.commonMap := by
  unfold boundary
  apply bring_natural
  exact a.edge_square i

def globalMap : M.glued ⟶ N.glued :=
  pullback.lift (M.proj Side.zero ≫ (push (ι Side.zero)).map (a.localMap Side.zero))
    (M.proj Side.infinity ≫ (push (ι Side.infinity)).map (a.localMap Side.infinity))
    (by rw [Category.assoc, Category.assoc, square, square, ← Category.assoc,
      M.match_res, Category.assoc])

theorem proj_map (i : Side.{u}) :
    a.globalMap ≫ N.proj i = M.proj i ≫ (push (ι i)).map (a.localMap i) := by
  cases i
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

private theorem section_local (i : Side.{u}) (x : M.chart.M) :
    (a.localMap i).val.app (op ⊤) (M.chart.sectionOf x) = N.chart.sectionOf (a.poly i x) :=
  Frame.arrow_section (U := M.chart) (V := N.chart) _ _

theorem comp_id (b : Arrow N M) (h : ∀ i x, b.poly i (a.poly i x) = x) :
    a.globalMap ≫ b.globalMap = 𝟙 _ := by
  apply M.ext
  intro i
  have e : a.localMap i ≫ b.localMap i = 𝟙 _ := by
    apply Frame.ext (U := M.chart)
    intro x
    change (b.localMap i).val.app (op ⊤) ((a.localMap i).val.app (op ⊤) (M.chart.sectionOf x)) = _
    rw [section_local, section_local, h]
    rfl
  rw [Category.assoc, proj_map, ← Category.assoc, proj_map, Category.assoc,
    ← Functor.map_comp, e, (push (ι i)).map_id, Category.comp_id, Category.id_comp]

theorem sum_id (b : Arrow N M) (c : Arrow M T) (e : Arrow T M)
    (h : ∀ i x, b.poly i (a.poly i x) + e.poly i (c.poly i x) = x) :
    a.globalMap ≫ b.globalMap + c.globalMap ≫ e.globalMap = 𝟙 _ := by
  apply M.ext
  intro i
  have g : (a.localMap i ≫ b.localMap i) + (c.localMap i ≫ e.localMap i) = 𝟙 _ := by
    apply Frame.ext (U := M.chart)
    intro x
    change (b.localMap i).val.app (op ⊤) ((a.localMap i).val.app (op ⊤) (M.chart.sectionOf x)) +
      (e.localMap i).val.app (op ⊤) ((c.localMap i).val.app (op ⊤) (M.chart.sectionOf x)) = _
    rw [section_local, section_local, section_local, section_local, ← Frame.section_add, h]
    rfl
  have add (u v : M.chart.sheaf ⟶ M.chart.sheaf) :
      (push (ι i)).map u + (push (ι i)).map v = (push (ι i)).map (u + v) := rfl
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, proj_map, proj_map,
    ← Category.assoc, proj_map, ← Category.assoc c.globalMap, proj_map,
    Category.assoc, Category.assoc, ← Preadditive.comp_add,
    ← Functor.map_comp, ← Functor.map_comp, add, g, (push (ι i)).map_id, Category.comp_id,
    Category.id_comp]

theorem comp_zero (b : Arrow N T) (h : ∀ i x, b.poly i (a.poly i x) = 0) :
    a.globalMap ≫ b.globalMap = 0 := by
  apply T.ext
  intro i
  have e : a.localMap i ≫ b.localMap i = 0 := by
    apply Frame.ext (U := M.chart)
    intro x
    change (b.localMap i).val.app (op ⊤) ((a.localMap i).val.app (op ⊤) (M.chart.sectionOf x)) = _
    rw [section_local, section_local, h]
    exact map_zero (GLCAffineTildeHomEquiv.numeratorMap T.chart.M ≫
      GLCAffineTildeHomEquiv.globalMap T.chart.iso.hom).hom
  have z : (push (ι i)).map (0 : M.chart.sheaf ⟶ T.chart.sheaf) = 0 := rfl
  rw [Category.assoc, proj_map, ← Category.assoc, proj_map, Category.assoc,
    ← Functor.map_comp, e, z, Limits.comp_zero, Limits.zero_comp]

end Arrow
end Data
end
end GLC1.ProjectiveLine.Cartier.Direct
