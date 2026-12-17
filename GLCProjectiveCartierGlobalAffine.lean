import GLCProjectiveCartierGlobalPower
import GLCProjectiveCartierGlobalSquare

/-! The two affine direct images carry exactly the restriction maps
used in the Cartier calculation, including the signed form factor. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Global
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Direct Polynomial
open GLCAffineTildeUnit GLCAffineTildeLocalQuotient

section
variable {R : Type u} [CommRing R]

private theorem unit_num (m : R) :
    (sheafIso (R := R)).hom.val.app (op ⊤) ((ordinary R).sectionOf m) = StructureSheaf.toOpen R ⊤ m := by
  rw [StructureSheaf.toOpen_eq_const]
  exact sheafIso_fraction ⊤ m 1 (fun _ _ => Submonoid.one_mem _)

private theorem unit_inv (m : R) :
    (sheafIso (R := R)).inv.val.app (op ⊤) (StructureSheaf.toOpen R ⊤ m) = (ordinary R).sectionOf m := by
  rw [← unit_num]
  exact congrArg (fun f : (ordinary R).sheaf ⟶ (ordinary R).sheaf =>
    f.val.app (op ⊤) ((ordinary R).sectionOf m)) (sheafIso (R := R)).hom_inv_id

end

private theorem compare_on_top {S T : Scheme.{u}} {a : T ⟶ T} {b : S ⟶ S} {i : S ⟶ T}
    {M N : T.Modules} {D E : S.Modules}
    (e : i ≫ a = b ≫ i) (u : (push a).obj M ≅ N) (v : (push b).obj D ≅ E)
    (r : M ⟶ (push i).obj D) (s : N ⟶ (push i).obj E)
    (x : N.val.obj (op ⊤)) (y : E.val.obj (op ⊤))
    (m : M.val.obj (op ⊤)) (n : D.val.obj (op ⊤))
    (hx : u.inv.val.app (op ⊤) x = m) (hy : v.inv.val.app (op ⊤) y = n)
    (hr : r.val.app (op ⊤) m = n) (hs : s.val.app (op ⊤) x = y) :
    s.val.app (op ⊤) x = (u.inv ≫ (push a).map r ≫ (swap e D).hom ≫
      (push i).map v.hom).val.app (op ⊤) x := by
  change _ = v.hom.val.app (op ⊤) ((swap e D).hom.val.app (op ⊤)
    (r.val.app (op ⊤) (u.inv.val.app (op ⊤) x)))
  rw [hx, hr, swap_top, ← hy, hs]
  exact (congrArg (fun f : E ⟶ E => f.val.app (op ⊤) y) v.inv_hom_id).symm

private theorem mapped_inv {S T : Scheme.{u}} (i : S ⟶ T) {M N : S.Modules} (e : M ≅ N)
    (x : N.val.obj (op ⊤)) (y : M.val.obj (op ⊤)) (h : e.inv.val.app (op ⊤) x = y) :
    ((push i).mapIso e).inv.val.app (op ⊤) x = y := h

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

def affine : (push a₀).obj (downstairs k t).chart.sheaf ≅ (upstairs k p t).chart.sheaf :=
  (push a₀).mapIso (sheafIso (R := k[X]))

def laurent : (push b₀).obj (downstairs k t).common.sheaf ≅ (upstairs k p t).common.sheaf :=
  (push b₀).mapIso (sheafIso (R := L₀))

section
variable {R : Type u} [CommRing R] [IsPrincipalIdealRing R] (φ : R →+* R)
local notation "Φ" => Spec.map (CommRingCat.ofHom φ)

theorem image_inv (x : R) :
    ((push Φ).mapIso (sheafIso (R := R))).inv.val.app (op ⊤) ((image φ).sectionOf x) =
      (ordinary R).sectionOf x := by
  have e : (image φ).sectionOf x = StructureSheaf.toOpen R ⊤ x := directIso_num φ ⊤ x
  have h := unit_inv x
  have f := mapped_inv Φ (sheafIso (R := R)) (StructureSheaf.toOpen R ⊤ x)
    ((ordinary R).sectionOf x) h
  rw [e]
  exact f

end

attribute [local instance] laurent_principal

private theorem restrict_section (H : Direct.Data k) (i : Side.{u}) (m : H.chart.M) :
    (H.restrict i).val.app (op ⊤) (H.chart.sectionOf m) = H.common.sectionOf (H.res i m) :=
  Frame.edge_section _ (U := H.chart) (T := H.common) (H.res i) m

theorem commuting (i : Side.{u}) :
    (affine k p t).hom ≫ (upstairs k p t).restrict i =
      (push a₀).map ((downstairs k t).restrict i) ≫
        (swap (chart_stretch k p i) (downstairs k t).common.sheaf).hom ≫
          (push (j i)).map (laurent k p t).hom := by
  refine (Iso.eq_inv_comp (affine k p t)).mp ?_
  apply Frame.ext (U := (upstairs k p t).chart)
  intro f
  let H := upstairs k p t
  let D := downstairs k t
  have r := compare_on_top (chart_stretch k p i) (affine k p t) (laurent k p t)
    (D.restrict i) (H.restrict i) (H.chart.sectionOf f) (H.common.sectionOf (H.res i f))
    (D.chart.sectionOf f) (D.common.sectionOf (D.res i f))
    (image_inv (expand k p).toRingHom f) (image_inv (stretch k p).toRingHom (D.res i f))
    (restrict_section k D i f) (restrict_section k H i f)
  exact r

end
end GLC1.ProjectiveLine.Cartier.Global
