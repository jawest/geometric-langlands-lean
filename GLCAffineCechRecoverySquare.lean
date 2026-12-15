import GLCAffineCechRecovery
import GLCAffineCechGeometric

/-! The recovery square for associated sheaves on the actual affine double overlap. -/

open CategoryTheory AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffineOverlapScheme
open GLCAffineCechSheaf GLCAffineCechGeometric GLCAmitsurCoaction GLCAmitsurRoundTrip

namespace GLCAffineCechRecovery
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 220
set_option maxHeartbeats 200000

private theorem paste {C : Type u} {H : Type v} [Category C] [Category H]
    (L R : C ⥤ H) {X Y P Q : C} (i : X ≅ P) (j : Y ≅ Q) (a : X ⟶ Y) (b : P ⟶ Q)
    (s t : L.obj X ≅ R.obj X) (p : L.obj P ≅ R.obj P) (q : L.obj Q ≅ R.obj Q)
    (e : s = t) (h : L.mapIso i ≪≫ p = s ≪≫ R.mapIso i)
    (m : L.map b ≫ q.hom = p.hom ≫ R.map b) (n : a ≫ j.hom = i.hom ≫ b) :
    L.map (a ≫ j.hom) ≫ q.hom = t.hom ≫ R.map (i.hom ≫ b) := by
  have k := congrArg Iso.hom h
  simp only [Iso.trans_hom, Functor.mapIso_hom] at k
  rw [n, L.map_comp, R.map_comp, Category.assoc, m, ← Category.assoc, k, e, Category.assoc]

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
variable {P Q : ModuleCat.{u} B} [Module A P] [IsScalarTower A B P]
  [Module A Q] [IsScalarTower A B Q] {D : Datum A B P} {D' : Datum A B Q}

local notation "I" => invariantModule A B P D
local notation "J" => invariantModule A B Q D'
local notation "cov" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "L" => pull (first A B)
local notation "R₂" => pull (second A B)

/-- On the double overlap the geometric transition of the invariant sheaf
intertwines with the supplied transition on Q. The first projection uses the
map on invariants followed by recovery, the second uses recovery followed by f.
Taking the identity map gives the recovery square for a single datum. -/
theorem recoverIso_geometric_natural (f : P ⟶ Q) (hf : Preserves A B D D' f.hom) :
    (L).map ((pull cov).map ((tildeFunctor A).map
      (ModuleCat.ofHom (X := I) (Y := J) (mapInvariants A B f.hom hf))) ≫
        (recoverIso A B Q D').hom) ≫ (cechSheafIso A B Q D').hom =
      (geometric A B I).hom ≫ (R₂).map ((recoverIso A B P D).hom ≫ (tildeFunctor B).map f) :=
  paste L R₂ (recoverIso A B P D) (recoverIso A B Q D')
    ((pull cov).map ((tildeFunctor A).map
      (ModuleCat.ofHom (X := I) (Y := J) (mapInvariants A B f.hom hf))))
    ((tildeFunctor B).map f) (invariantTransition A B P D) (geometric A B I)
    (cechSheafIso A B P D) (cechSheafIso A B Q D')
    (transported_eq_geometric A B I) (recoverIso_overlap A B P D)
    (cechSheafIso_natural A B f hf) (recoverIso_natural A B f hf)

end
end GLCAffineCechRecovery
