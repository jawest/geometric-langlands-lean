import GLCAffineCartierTensorLine
import GLCProjectiveLineFormGluing

/-!
# Changing overlap presentations for scalar sections

Keep the equality of each composite with the specified inclusion in
the boundary map. This allows an isomorphism of overlap schemes to
transport the actual parallel arrows on the glued scheme.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCSchemeModuleScalar
open GLC1.ProjectiveLine.Equalizer (boundary)
namespace GLCAffineCartier.Signed
open Forms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

variable {V W X Z : Scheme.{u}} (i : X ⟶ Z) (f : W ⟶ X) (s : W ⟶ Z) (h : f ≫ i = s)

def edge : (push i).obj (functions X) ⟶ (push s).obj (functions W) :=
  boundary i f s h _ _ (pullUnitIso f).hom

private theorem edge_def :
    edge i f (f ≫ i) rfl = (push i).map (toPushUnit f) := by
  change (push i).map ((schemeAdj f).homEquiv _ _ (pullUnitIso f).hom) = _
  rw [show (schemeAdj f).homEquiv _ _ (pullUnitIso f).hom = toPushUnit f from
    pullUnitIso_transpose f]

theorem edge_comp (u : V ⟶ W) (g : V ⟶ X) (t : V ⟶ Z)
    (e : u ≫ f = g) (d : u ≫ s = t) (l : g ≫ i = t) :
    edge i f s h ≫ edge s u t d = edge i g t l := by
  subst g s t
  rw [edge_def, edge_def]
  have h' : toPushUnit f ≫ (push f).map (toPushUnit u) = toPushUnit (u ≫ f) := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    rintro ⟨U⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (toPushUnit u).val.app (op (f ⁻¹ᵁ U)) ((toPushUnit f).val.app (op U) x) =
      (toPushUnit (u ≫ f)).val.app (op U) x
    rw [toPushUnit_app f, toPushUnit_app u, toPushUnit_app (u ≫ f)]
    rfl
  have hh : edge (f ≫ i) u ((u ≫ f) ≫ i) d = (push (f ≫ i)).map (toPushUnit u) :=
    edge_def (f ≫ i) u
  rw [hh, ← h', Functor.map_comp]
  rfl

theorem edge_scalar (a : Γ(X, ⊤)) :
    (push i).map (scalar a) ≫ edge i f s h =
      edge i f s h ≫ (push s).map (scalar (f.appTop a)) := by
  subst s
  rw [edge_def, ← Functor.map_comp, toPushUnit_scalar, Functor.map_comp]
  rfl

theorem boundary_post {M : X.Modules} {N D : W.Modules}
    (r : (pull f).obj M ⟶ N) (v : N ⟶ D) :
    boundary i f s h M N r ≫ (push s).map v = boundary i f s h M D (r ≫ v) := by
  subst s
  change (push i).map ((schemeAdj f).homEquiv _ _ r) ≫
    (push i).map ((push f).map v) = (push i).map ((schemeAdj f).homEquiv _ _ (r ≫ v))
  rw [Adjunction.homEquiv_naturality_right, Functor.map_comp]

theorem boundary_frame {M : X.Modules} (r : M ⟶ functions X) :
    boundary i f s h M (functions W) ((pull f).map r ≫ (pullUnitIso f).hom) =
      (push i).map r ≫ edge i f s h := by
  subst s
  change (push i).map ((schemeAdj f).homEquiv _ _ ((pull f).map r ≫ (pullUnitIso f).hom)) = _
  rw [Adjunction.homEquiv_naturality_left, Functor.map_comp]
  rfl

theorem push_neg {M N : X.Modules} (r : M ⟶ N) : (push i).map (-r) = -(push i).map r := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  rfl

end
end GLCAffineCartier.Signed
