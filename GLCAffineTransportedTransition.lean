import GLCAffineTripleSheaf
import GLCAffinePullbackNatural

/-! Transport of a tilde comparison through a further affine pullback. -/

open CategoryTheory AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffinePullbackTower GLCAffineTripleSheaf
open GLCAffineTildeFunctor GLCAffinePullbackNatural GLCAffinePullbackHom

namespace GLCAffineTransportedTransition
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

section Category
variable {C : Type u} [Category.{v} C]
variable {L R L' R' H J M P U V : C}

/-- Transport a morphism around two compatible endpoint comparisons. -/
theorem commute_of_routes
    (p : L ≅ L') (r : R ≅ R') (c : L ≅ H) (d : R ≅ J)
    (n : H ≅ M) (m : J ≅ P) (a : M ≅ U) (b : P ≅ V)
    (x : L' ≅ U) (y : R' ≅ V) (h : H ⟶ J) (k : M ⟶ P)
    (hp : p.hom ≫ x.hom = c.hom ≫ n.hom ≫ a.hom)
    (hr : r.hom ≫ y.hom = d.hom ≫ m.hom ≫ b.hom)
    (hn : h ≫ m.hom = n.hom ≫ k) :
    p.inv ≫ c.hom ≫ h ≫ d.inv ≫ r.hom ≫ y.hom =
      x.hom ≫ a.inv ≫ k ≫ b.hom := by
  have hy : d.inv ≫ r.hom ≫ y.hom = m.hom ≫ b.hom := by
    rw [hr, Iso.inv_hom_id_assoc]
  have hx : p.inv ≫ c.hom ≫ n.hom = x.hom ≫ a.inv := by
    apply (cancel_mono a.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← hp, Iso.inv_hom_id_assoc]
  rw [hy, ← Category.assoc h m.hom, hn]
  simp only [Category.assoc]
  rw [← Category.assoc c.hom n.hom, ← Category.assoc p.inv (c.hom ≫ n.hom), hx]
  simp only [Category.assoc]

end Category


section Schemes
variable {X Y Z : Scheme.{u}} {q : X ⟶ Y} {f g : Y ⟶ Z} {f' g' : X ⟶ Z}
variable {C : Type w} [Category.{v} C]
variable {F : C ⥤ Y.Modules} {G : C ⥤ X.Modules}
variable {K : Z.Modules} {U V : C} {U' V' : X.Modules}

/-- Re-express a pulled-back transition using any natural comparison for its
model functor, provided both endpoint squares commute. In the affine case
`n` is the comparison between pullback of tilde and tensor extension. -/
theorem transported_transition
    (n : F ⋙ pull q ≅ G)
    (ef : q ≫ f = f') (eg : q ≫ g = g')
    (α : (pull f).obj K ≅ F.obj U) (β : (pull g).obj K ≅ F.obj V)
    (h : U ≅ V)
    (α' : (pull f').obj K ≅ U') (β' : (pull g').obj K ≅ V')
    (a : G.obj U ≅ U') (b : G.obj V ≅ V')
    (ha : ((pullAlong ef).app K).hom ≫ α'.hom =
      (pull q).map α.hom ≫ (n.app U).hom ≫ a.hom)
    (hb : ((pullAlong eg).app K).hom ≫ β'.hom =
      (pull q).map β.hom ≫ (n.app V).hom ≫ b.hom) :
    (transportPair ef eg (α ≪≫ F.mapIso h ≪≫ β.symm)).hom ≫ β'.hom =
      α'.hom ≫ a.inv ≫ G.map h.hom ≫ b.hom := by
  have hn : (pull q).map (F.map h.hom) ≫ (n.app V).hom =
      (n.app U).hom ≫ G.map h.hom := n.hom.naturality h.hom
  simpa only [transportPair, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.mapIso_inv, Functor.map_comp, Category.assoc] using
    commute_of_routes (C := X.Modules) ((pullAlong ef).app K) ((pullAlong eg).app K)
      ((pull q).mapIso α) ((pull q).mapIso β) (n.app U) (n.app V) a b α' β'
      ((pull q).map (F.map h.hom)) (G.map h.hom) ha hb hn

end Schemes
end
end GLCAffineTransportedTransition
