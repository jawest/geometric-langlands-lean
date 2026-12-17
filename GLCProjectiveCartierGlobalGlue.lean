import GLCProjectiveCartierGlobalAffine

/-! Ordinary direct image preserves the pullback defining matching
sections. The comparison records both projections to affine direct images. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Global
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Direct Polynomial

private theorem via_inv_top {S T : Scheme.{u}} {a : S ⟶ S} {F : T ⟶ T}
    {i : S ⟶ T} (e : i ≫ F = a ≫ i) {M N : S.Modules}
    (u : (push a).obj M ≅ N) (x : N.val.obj (op ⊤)) :
    (via e u).inv.val.app (op ⊤) x = u.inv.val.app (op ⊤) x := by
  have h := swap_top e M ((via e u).inv.val.app (op ⊤) x)
  refine h.symm.trans ?_
  exact congrArg (fun f : (push i).obj ((push a).obj M) ⟶ (push i).obj ((push a).obj M) =>
    f.val.app (op ⊤) (u.inv.val.app (op ⊤) x)) (swap e M).inv_hom_id

variable (k : Type u) [Field k] (p : ℕ)
local notation "L₀" => LaurentPolynomial k
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "a₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (expand k p)))
local notation "b₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (stretch k p)))
variable (t : k[X])

def chartIso (i : Side.{u}) :
    (push (power k p)).obj ((push (ι i)).obj (downstairs k t).chart.sheaf) ≅
      (push (ι i)).obj (upstairs k p t).chart.sheaf :=
  via (chart_power k p i) (affine k p t)

def commonIso :
    (push (power k p)).obj ((push (l₀)).obj (downstairs k t).common.sheaf) ≅
      (push (l₀)).obj (upstairs k p t).common.sheaf :=
  via (common_power k p) (laurent k p t)

attribute [local instance] laurent_principal

theorem common_inverse (m : L₀) :
    (commonIso k p t).inv.val.app (op ⊤) (StructureSheaf.toOpen L₀ ⊤ m) =
      GLCAffineTildeHomUnique.numerator (ModuleCat.of L₀ L₀) ⊤ m := by
  have h := image_inv (stretch k p).toRingHom m
  have e : (image (stretch k p).toRingHom).sectionOf m = StructureSheaf.toOpen L₀ ⊤ m :=
    directIso_num (stretch k p).toRingHom ⊤ m
  have g := via_inv_top (common_power k p) (laurent k p t)
    ((upstairs k p t).common.sectionOf m)
  rw [← e]
  exact g.trans h

theorem boundary_square (i : Side.{u}) :
    (push (power k p)).map ((downstairs k t).boundary i) ≫ (commonIso k p t).hom =
      (chartIso k p t i).hom ≫ (upstairs k p t).boundary i :=
  paste (common_chart k i) (chart_power k p i) (chart_stretch k p i) (common_power k p)
    (affine k p t) (laurent k p t) _ _ (commuting k p t i)

/-- The global direct image before any choice of comparison. -/
abbrev term := (push (power k p)).obj (downstairs k t).glued

def chartProjection (i : Side.{u}) :
    term k p t ⟶ (push (ι i)).obj (upstairs k p t).chart.sheaf :=
  (push (power k p)).map ((downstairs k t).proj i) ≫ (chartIso k p t i).hom

theorem matching :
    IsPullback (chartProjection k p t Side.zero) (chartProjection k p t Side.infinity)
      ((upstairs k p t).boundary Side.zero) ((upstairs k p t).boundary Side.infinity) := by
  have s := (IsPullback.of_hasPullback ((downstairs k t).boundary Side.zero)
    ((downstairs k t).boundary Side.infinity)).map (push (power k p))
  exact s.of_iso (Iso.refl _) (chartIso k p t Side.zero) (chartIso k p t Side.infinity)
    (commonIso k p t) (Category.id_comp _).symm (Category.id_comp _).symm
    (boundary_square k p t Side.zero) (boundary_square k p t Side.infinity)

def comparison : term k p t ≅ (upstairs k p t).glued :=
  (matching k p t).isoPullback

theorem comparison_chart (i : Side.{u}) :
    (comparison k p t).hom ≫ (upstairs k p t).proj i = chartProjection k p t i := by
  cases i
  · exact (matching k p t).isoPullback_hom_fst
  · exact (matching k p t).isoPullback_hom_snd

end
end GLC1.ProjectiveLine.Cartier.Global
