import GLCAffineCechRecoverySquare
import GLCAffineCartierNumerators

/-! Morphism descent for associated sheaves with supplied coactions.
The input is a sheaf map on Spec B and its actual two-projection square. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffinePullbackNatural
open GLCAffineOverlapScheme GLCAffineOverlapModule GLCAffineCechSheaf
open GLCAmitsurCoaction GLCAmitsurRoundTrip GLCAffineCechRecovery
open GLCAffineCartier.Descent (tilde_numerator)
open GLCAffineCartier.Geometry (numerator_injective)
open GLCAffineCartier.Full (tilde_full)

namespace GLCAffineCechHom
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 500
set_option quotPrecheck false

theorem tilde_faithful (R : Type u) [CommRing R] : (tildeFunctor R).Faithful where
  map_injective := by
    intro M N a b h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply numerator_injective N
    rw [← tilde_numerator a, ← tilde_numerator b, h]

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "cov" => Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- Faithfully flat scalar extension detects equality of maps of associated sheaves. -/
theorem pull_injective [Module.FaithfullyFlat A B] (M N : ModuleCat.{u} A) :
    Function.Injective (fun a : tilde M ⟶ tilde N => (pull cov).map a) := by
  intro a b h
  obtain ⟨f, rfl⟩ := tilde_full M a
  obtain ⟨g, rfl⟩ := tilde_full M b
  have e := (pullToTensor_natural (S := B) f).symm.trans
    ((congrArg (fun z => z ≫ GLCAffineTildeBaseChangeMap.pullToTensor (S := B) N) h).trans
      (pullToTensor_natural (S := B) g))
  letI := GLCAffinePullbackHom.pullToTensor_isIso (S := B) M
  letI := tilde_faithful B
  have m := (tildeFunctor B).map_injective ((cancel_epi _).mp e)
  apply congrArg ((tildeFunctor A).map)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply GLCAmitsurModule.unit_injective A B N
  exact congrArg (fun u : (tensorFunctor A B).obj M ⟶ (tensorFunctor A B).obj N =>
    u.hom ((1 : B) ⊗ₜ[A] x)) m

variable {P Q : ModuleCat.{u} B} [Module A P] [IsScalarTower A B P]
    [Module A Q] [IsScalarTower A B Q] (D : Datum A B P) (E : Datum A B Q)

/-- Commutativity with the supplied transition on the actual affine double overlap. -/
def Matches (u : tilde P ⟶ tilde Q) : Prop :=
  (pull (first A B)).map u ≫ (cechSheafIso A B Q E).hom =
    (cechSheafIso A B P D).hom ≫ (pull (second A B)).map u

theorem matches_iff (f : P ⟶ Q) :
    Matches A B D E ((tildeFunctor B).map f) ↔ Preserves A B D E f.hom := by
  letI := tilde_faithful (RightRing A B)
  exact ⟨preserves_of_cechSheafIso A B f, cechSheafIso_natural A B f⟩

/-- Recover the unique equivariant module map from a compatible sheaf map. -/
theorem extract (u : tilde P ⟶ tilde Q) (h : Matches A B D E u) :
    ∃! f : P ⟶ Q, Preserves A B D E f.hom ∧ (tildeFunctor B).map f = u := by
  obtain ⟨f, rfl⟩ := tilde_full P u
  letI := tilde_faithful B
  exact ⟨f, ⟨(matches_iff A B D E f).mp h, rfl⟩, fun _ e => (tildeFunctor B).map_injective e.2⟩

local notation "I" => invariantModule A B P D
local notation "J" => invariantModule A B Q E

/-- Descend the sheaf map to invariants. The comparison with the original
map uses the actual pullback and both recovery isomorphisms on Spec B. -/
theorem descend [Module.FaithfullyFlat A B] (u : tilde P ⟶ tilde Q) (h : Matches A B D E u) :
    ∃! a : tilde I ⟶ tilde J, (pull cov).map a ≫ (recoverIso A B Q E).hom =
      (recoverIso A B P D).hom ≫ u := by
  obtain ⟨f, ⟨hf, rfl⟩, _⟩ := extract A B D E u h
  have n := recoverIso_natural A B (P := P) (Q := Q) (D := D) (D' := E) f hf
  refine ⟨(tildeFunctor A).map (ModuleCat.ofHom (X := I) (Y := J)
    (mapInvariants A B f.hom hf)), n, ?_⟩
  intro a ha
  apply pull_injective A B I J
  exact (cancel_mono (recoverIso A B Q E).hom).mp (ha.trans n.symm)

open GLCAffineCechGeometric
local notation "L" => pull (first A B)
local notation "R₂" => pull (second A B)

private theorem natural (M N : ModuleCat.{u} A) (a : tilde M ⟶ tilde N) :
    (L).map ((pull cov).map a) ≫ (geometric A B N).hom =
      (geometric A B M).hom ≫ (R₂).map ((pull cov).map a) := by
  simp only [geometric, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  change ((pull cov) ⋙ L).map a ≫ _ = _ ≫ ((pull cov) ⋙ R₂).map a
  rw [← Category.assoc, NatTrans.naturality, Category.assoc, NatTrans.naturality,
    Category.assoc]

private theorem conjugate {C H : Type*} [Category C] [Category H]
    (F G : C ⥤ H) {X Y P Q : C} (i : X ≅ P) (j : Y ≅ Q)
    (s : F.obj X ≅ G.obj X) (t : F.obj Y ≅ G.obj Y)
    (p : F.obj P ≅ G.obj P) (q : F.obj Q ≅ G.obj Q)
    (a : X ⟶ Y)
    (hi : F.map i.hom ≫ p.hom = s.hom ≫ G.map i.hom)
    (hj : F.map j.hom ≫ q.hom = t.hom ≫ G.map j.hom)
    (ha : F.map a ≫ t.hom = s.hom ≫ G.map a) :
    F.map (i.inv ≫ a ≫ j.hom) ≫ q.hom = p.hom ≫ G.map (i.inv ≫ a ≫ j.hom) := by
  apply (cancel_epi (F.map i.hom)).mp
  rw [← Category.assoc, ← F.map_comp, Iso.hom_inv_id_assoc, F.map_comp,
    Category.assoc, hj, ← Category.assoc, ha, Category.assoc,
    ← Category.assoc _ p.hom, hi, Category.assoc, ← G.map_comp i.hom,
    Iso.hom_inv_id_assoc, G.map_comp]

section Flat
variable [Module.Flat A B]

private theorem recovery :
    (L).map (recoverIso A B P D).hom ≫ (cechSheafIso A B P D).hom =
      (geometric A B I).hom ≫ (R₂).map (recoverIso A B P D).hom := by
  have h := recoverIso_overlap A B P D
  change _ = transported A B I ≪≫ _ at h
  rw [transported_eq_geometric] at h
  exact congrArg Iso.hom h

/-- Pull a map back and change frames by the recovery isomorphisms. -/
def ascend (a : tilde I ⟶ tilde J) : {u : tilde P ⟶ tilde Q // Matches A B D E u} :=
  ⟨(recoverIso A B P D).inv ≫ (pull cov).map a ≫ (recoverIso A B Q E).hom,
    conjugate L R₂ (recoverIso A B P D) (recoverIso A B Q E)
      (geometric A B I) (geometric A B J) (cechSheafIso A B P D) (cechSheafIso A B Q E)
      ((pull cov).map a) (recovery A B D) (recovery A B E) (natural A B I J a)⟩

end Flat

/-- The full Hom comparison for associated sheaves with coaction transitions.
Its forward map is geometric pullback in the recovery frames. -/
def homEquiv [Module.FaithfullyFlat A B] :
    (tilde I ⟶ tilde J) ≃ {u : tilde P ⟶ tilde Q // Matches A B D E u} :=
  Equiv.ofBijective (ascend A B D E) (by
    constructor
    · intro a b e
      have h := congrArg Subtype.val e
      apply pull_injective A B I J
      exact (cancel_mono (recoverIso A B Q E).hom).mp
        ((cancel_epi (recoverIso A B P D).inv).mp h)
    · rintro ⟨u, h⟩
      obtain ⟨a, ha, _⟩ := descend A B D E u h
      refine ⟨a, Subtype.ext ?_⟩
      change (recoverIso A B P D).inv ≫ (pull cov).map a ≫ (recoverIso A B Q E).hom = u
      rw [ha, Iso.inv_hom_id_assoc])

end
end GLCAffineCechHom
