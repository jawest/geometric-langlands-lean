import GLCProjectiveAFrameGlobal

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

section
variable {X Y W Z : Scheme.{u}} {S : Z.Modules} {M : Y.Modules} {N : X.Modules}
  (j : Y ⟶ Z) (p : X ⟶ Y) (w : X ⟶ Z) (h : p ≫ j = w)

def post (a : S ⟶ (push j).obj M) (b : M ⟶ (push p).obj N) : S ⟶ (push w).obj N :=
  a ≫ bring j p w h b

include h in
theorem trans (e : (pull j).obj S ≅ M) (t : (pull p).obj M ⟶ N) :
    (schemeAdj w).homEquiv _ _ ((Charts.onOverlap j p w h e).hom ≫ t) =
    post j p w h ((schemeAdj j).homEquiv _ _ e.hom) ((schemeAdj p).homEquiv _ _ t) := by
  subst w
  rw [Charts.onOverlap_adjoint]
  simp only [Equalizer.boundary, pushCompIso, Iso.refl_inv, NatTrans.id_app,
    eqToHom_refl, Category.comp_id]
  rfl

include h in
theorem units : post j p w h (toPushUnit j) (toPushUnit p) = toPushUnit w := by
  subst w
  ext U
  let a : Γ(Z, U.unop) := 1
  change (toPushUnit p).val.app (op (j ⁻¹ᵁ U.unop))
    ((toPushUnit j).val.app (op U.unop) a) = (toPushUnit (p ≫ j)).val.app (op U.unop) a
  rw [toPushUnit_app, toPushUnit_app, toPushUnit_app]
  rfl

include h in
theorem triple (g : W ⟶ X) (m : W ⟶ Y) (v : W ⟶ Z)
    (hm : g ≫ p = m) (hv : g ≫ w = v) (a : S ⟶ (push j).obj M)
    (b : M ⟶ 𝒪 Y) :
    post w g v hv (post j p w h a (b ≫ toPushUnit p)) (toPushUnit g) =
    post j m v (by rw [← hm, Category.assoc, h, hv]) a (b ≫ toPushUnit m) := by
  subst w v m
  rw [← units p g _ rfl]
  unfold post
  simp only [bring, Functor.map_comp, Category.assoc]
  rfl

include h in
theorem after (a : S ⟶ (push j).obj M) (b : M ⟶ (push p).obj N)
    {D : X.Modules} (c : N ⟶ D) :
    post j p w h a b ≫ (push w).map c = post j p w h a (b ≫ (push p).map c) := by
  subst w
  simp only [post, bring, Functor.map_comp, Category.assoc]
  rfl

end

end
end GLC1.ProjectiveLine.Infer
