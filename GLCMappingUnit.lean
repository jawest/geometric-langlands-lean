import GLCMappingSingle

/-!
# Mapping out of the free module in degree zero

Evaluation at one identifies the linear mapping complex from the free
rank-one module in degree zero with the target, naturally in the target.
-/

open CategoryTheory
open CochainComplex.HomComplex
set_option warningAsError true

namespace GLCFoundations

variable (k : Type*) [CommRing k]

/-- The free rank-one module, placed in cohomological degree zero. -/
noncomputable abbrev unitComplex : CochainComplex (ModuleCat k) ℤ :=
  singleAt (ModuleCat.of k k) 0

variable (G : CochainComplex (ModuleCat k) ℤ)

private noncomputable abbrev unitX :
    (unitComplex k).X 0 ≅ ModuleCat.of k k :=
  HomologicalComplex.singleObjXIsoOfEq _ 0 (ModuleCat.of k k) 0 rfl

/-- Evaluate the only possible source component on its free generator. -/
noncomputable def evalUnit (n : ℤ) :
    Cochain (unitComplex k) G n →ₗ[k] G.X n where
  toFun z := (z.v 0 n (zero_add n)).hom ((unitX k).inv.hom 1)
  map_add' z w := by rw [Cochain.add_v]; rfl
  map_smul' a z := by rw [Cochain.smul_v]; rfl

theorem evalUnit_bijective (n : ℤ) : Function.Bijective (evalUnit k G n) := by
  constructor
  · intro z w h
    apply Cochain.ext
    intro p q hpq
    by_cases hp : p = 0
    · subst p
      have hqn : q = n := by simpa only [zero_add] using hpq.symm
      cases hqn
      apply (cancel_epi (unitX k).inv).mp
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (z.v 0 n _).hom ((unitX k).inv.hom r) =
        (w.v 0 n _).hom ((unitX k).inv.hom r)
      have hr : r • (1 : k) = r := mul_one r
      change (z.v 0 n _).hom ((unitX k).inv.hom 1) =
        (w.v 0 n _).hom ((unitX k).inv.hom 1) at h
      rw [← hr]; simp only [map_smul, h]
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 (ModuleCat.of k k) p hp).eq_of_src _ _
  · intro x
    let f : ModuleCat.of k k ⟶ G.X n := ModuleCat.ofHom
      { toFun := fun r => r • x
        map_add' := fun r s => add_smul r s x
        map_smul' := fun r s => mul_smul r s x }
    let z : Cochain (unitComplex k) G n := Cochain.mk fun p q hpq =>
      if hp : p = 0 then
        (HomologicalComplex.singleObjXIsoOfEq _ 0 (ModuleCat.of k k) p hp).hom ≫
          f ≫ eqToHom (congrArg G.X (show n = q by omega))
      else 0
    refine ⟨z, ?_⟩
    change (z.v 0 n (zero_add n)).hom ((unitX k).inv.hom 1) = x
    simp only [z, Cochain.mk_v, dite_true, eqToHom_refl, Category.comp_id]
    change (((unitX k).inv ≫ (unitX k).hom) ≫ f).hom 1 = x
    simp [f]

private noncomputable def evalUnitEquiv (n : ℤ) :
    Cochain (unitComplex k) G n ≃ₗ[k] G.X n :=
  { evalUnit k G n, Equiv.ofBijective (evalUnit k G n) (evalUnit_bijective k G n) with }

/-- Evaluation at one is an isomorphism of cochain complexes. -/
noncomputable def evalUnitIso : linearHomComplex k (unitComplex k) G ≅ G :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (evalUnitEquiv k G n).toModuleIso)
    (by
      intro i j hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change (G.d i j).hom ((z.v 0 i (zero_add i)).hom ((unitX k).inv.hom 1)) =
        ((δ i j z).v 0 j (zero_add j)).hom ((unitX k).inv.hom 1)
      have h : i + 1 = j := by
        simpa only [ComplexShape.up_Rel] using hij
      rw [δ_v i j h z 0 j (zero_add j) i 1 (by omega) (zero_add 1)]
      rw [HomologicalComplex.single_obj_d, Limits.zero_comp, smul_zero, add_zero]
      rfl)

/-- The chain isomorphism commutes with postcomposition by every chain map. -/
noncomputable def mappingUnitNatIso :
    mappingInTarget k (unitComplex k) ≅ 𝟭 (CochainComplex (ModuleCat k) ℤ) :=
  NatIso.ofComponents (evalUnitIso k) (by
    intro G H g
    ext1 n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((z.comp (Cochain.ofHom g) (add_zero n)).v 0 n (zero_add n)).hom
        ((unitX k).inv.hom 1) =
      (g.f n).hom ((z.v 0 n (zero_add n)).hom ((unitX k).inv.hom 1))
    rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
    rfl)

end GLCFoundations
