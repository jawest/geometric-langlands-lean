import GLCAffineCartierFaithful

/-!
# Restricting an actual sheaf arrow in two overlap frames

When the square on the first chart realizes a given overlap arrow,
compatibility of the source and target trivializations forces the second
square. Use the pullback composition isomorphism for the actual overlap.
-/

open CategoryTheory AlgebraicGeometry GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.Charts (onOverlap)
namespace GLCAffineCartier.Full
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

section
variable {A B : Type*} [Category A] [Category B] (L : A ⥤ B)
  {M N : A} {P Q : B} (e : L.obj M ≅ P) (d : L.obj N ≅ Q) (f : M ⟶ N)

def inFrame : P ⟶ Q := e.inv ≫ L.map f ≫ d.hom

theorem inFrame_spec (g : P ⟶ Q) (h : inFrame L e d f = g) :
    L.map f ≫ d.hom = e.hom ≫ g := by
  rw [← h, inFrame, Iso.hom_inv_id_assoc]

end

section
variable {X Y Z : Scheme.{u}} (j : Y ⟶ Z) (p : X ⟶ Y) (i : X ⟶ Z) (h : p ≫ j = i)
  {M N : Z.Modules} {P Q : Y.Modules} {U V : X.Modules}
  (e : (pull j).obj M ≅ P) (d : (pull j).obj N ≅ Q)
  (a : (pull p).obj P ≅ U) (b : (pull p).obj Q ≅ V)
  (f : M ⟶ N) (g : P ⟶ Q) (t : U ⟶ V)

theorem adjoint_iff :
    inFrame (pull j) e d f = g ↔
    f ≫ (schemeAdj j).homEquiv _ _ d.hom =
      (schemeAdj j).homEquiv _ _ e.hom ≫ (push j).map g := by
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right,
    Equiv.apply_eq_iff_eq, inFrame, Iso.inv_comp_eq]

private theorem natural_overlap (hfg : inFrame (pull j) e d f = g) :
    (pull i).map f ≫ (onOverlap j p i h d).hom =
      (onOverlap j p i h e).hom ≫ (pull p).map g := by
  subst i
  have hf := inFrame_spec _ _ _ _ _ hfg
  simp only [onOverlap, eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.id_comp,
    Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
  rw [(pullCompIso p j).inv.naturality_assoc, Category.assoc, Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp,
    hf]

theorem overlap_iff (hfg : inFrame (pull j) e d f = g) :
    (g ≫ (schemeAdj p).homEquiv _ _ b.hom =
      (schemeAdj p).homEquiv _ _ a.hom ≫ (push p).map t) ↔
    (pull i).map f ≫ (onOverlap j p i h d).hom ≫ b.hom =
      ((onOverlap j p i h e).hom ≫ a.hom) ≫ t := by
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right,
    Equiv.apply_eq_iff_eq, ← Category.assoc,
    natural_overlap j p i h e d f g hfg, Category.assoc, Category.assoc,
    cancel_epi]

end
end
end GLCAffineCartier.Full
