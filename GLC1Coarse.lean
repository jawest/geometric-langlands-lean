import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# GLC I §1.4: ordinary Hom-level normalization

The spectral and automorphic categories, orbit functor, and vacuum are
parameters. This is not a formalization of their geometric construction or
of the enriched (DG) identity in the paper.
-/

open CategoryTheory
set_option warningAsError true

universe vS vA uS uA

namespace GLC1

variable {S : Type uS} [Category.{vS} S]
variable {A : Type uA} [Category.{vA} A]

/-- Mathlib constructs the coarse right adjoint from objectwise
representability, natural in the spectral variable. -/
def coarse {orbit : S ⥤ A} {R : A → S}
    (e : ∀ s M, (orbit.obj s ⟶ M) ≃ (s ⟶ R M))
    (natural : ∀ (s t : S) (M : A) (f : s ⟶ t) (g : orbit.obj t ⟶ M),
      e s M (orbit.map f ≫ g) = f ≫ e t M g) : A ⥤ S :=
  Adjunction.rightAdjointOfEquiv e natural

/-- The adjunction for the coarse functor, as a Mathlib adjunction. -/
def coarseAdjunction {orbit : S ⥤ A} {R : A → S}
    (e : ∀ s M, (orbit.obj s ⟶ M) ≃ (s ⟶ R M))
    (natural : ∀ (s t : S) (M : A) (f : s ⟶ t) (g : orbit.obj t ⟶ M),
      e s M (orbit.map f ≫ g) = f ≫ e t M g) :
    orbit ⊣ coarse e natural :=
  Adjunction.adjunctionOfEquivRight e natural

/-- The vacuum normalization as a natural isomorphism of ordinary,
Type-valued Hom functors. Their Hom universes are taken to agree. -/
def whittakerNormalization {B : Type uA} [Category.{vS} B]
    {orbit : S ⥤ B} {L : B ⥤ S}
    (adj : orbit ⊣ L) (one : S) {vac : B} (h : orbit.obj one ≅ vac) :
    L ⋙ coyoneda.obj (Opposite.op one) ≅ coyoneda.obj (Opposite.op vac) :=
  NatIso.ofComponents
    (fun M => {
      hom := fun f => h.inv ≫ (adj.homEquiv one M).symm f
      inv := fun g => adj.homEquiv one M (h.hom ≫ g)
      hom_inv_id := by
        funext f
        change adj.homEquiv one M
          (h.hom ≫ h.inv ≫ (adj.homEquiv one M).symm f) = f
        rw [← Category.assoc, h.hom_inv_id, Category.id_comp, Equiv.apply_symm_apply]
      inv_hom_id := by
        funext g
        change h.inv ≫ (adj.homEquiv one M).symm
          (adj.homEquiv one M (h.hom ≫ g)) = g
        rw [Equiv.symm_apply_apply, ← Category.assoc, h.inv_hom_id, Category.id_comp] })
    (by
      intro M N g
      funext f
      change h.inv ≫ (adj.homEquiv one N).symm (f ≫ L.map g) =
        (h.inv ≫ (adj.homEquiv one M).symm f) ≫ g
      rw [adj.homEquiv_naturality_right_symm, Category.assoc])

end GLC1
