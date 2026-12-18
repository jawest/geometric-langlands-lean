import GLCSubstageExhaust
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}
open FieldStages.Mapping (chains maps maps_push level)
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber ComplexShape
open Simplicial Opposite

/-- All components of any shifted linear map fit at one stage. -/
theorem cochain_factor (a : BoundedFiniteFieldGrading A.X) {d : ℤ}
    (z : Cochain A X d) :
    ∃ S : Stage X, ∃ y : Cochain A (obj S) d,
      ((postcompose (R := k) (F := A) (inc S)).f d).hom y = z := by
  obtain ⟨S,h⟩ := finite_bound (X := X) (PerfectNerve.translate a (-d))
    (fun j => z.v (-d+j) j (by omega))
  refine ⟨S,Cochain.mk (fun i j hij => ModuleCat.ofHom ((z.v i j hij).hom.codRestrict (S.W j)
    (by have e : i = -d+j := by omega
        subst i
        exact h j))),?_⟩
  change Cochain.comp _ (Cochain.ofHom _) (add_zero d) = z
  apply Cochain.ext
  intro i j hij
  rw [Cochain.comp_zero_cochain_v,Cochain.ofHom_v,Cochain.mk_v]
  rfl

theorem cochain_inj (S : Stage X) (d : ℤ) :
    Function.Injective ((postcompose (R := k) (F := A) (inc S)).f d).hom := by
  intro f g h
  change Cochain.comp f (Cochain.ofHom _) (add_zero d) =
    Cochain.comp g (Cochain.ofHom _) (add_zero d) at h
  apply Cochain.ext
  intro i j hij
  have e := Cochain.congr_v h i j hij
  rw [Cochain.comp_zero_cochain_v,Cochain.comp_zero_cochain_v,Cochain.ofHom_v] at e
  exact (cancel_mono ((inc S).f j)).mp e

theorem read_lift (K : Ch k) (n : ℕ) (z : K.X (-(n : ℤ)))
    (h : (-(n : ℤ)) = 0 → (K.d (-(n : ℤ)) 1).hom z = 0) :
    ∃ x, (read K n).hom x = z := by
  cases n with
  | zero =>
    have hb : embeddingDownNat.BoundaryLE 0 :=
      embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
        (by intro i; change -(i : ℤ) ≠ 1; omega)
    let e := K.truncLE'XIsoCycles embeddingDownNat (i := 0) (i' := 0) rfl hb
    let f : ModuleCat.of k k ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ z)
    have hf : f ≫ K.d 0 1 = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (K.d 0 1).hom (r • z) = 0
      rw [map_smul,show (K.d 0 1).hom z = 0 from h rfl,smul_zero]
    let g := K.liftCycles f 1 ((up ℤ).next_eq' (by decide : (up ℤ).Rel 0 1)) hf
    refine ⟨(g ≫ e.inv).hom 1,?_⟩
    change (g ≫ e.inv ≫ e.hom ≫ K.iCycles 0).hom 1 = z
    rw [Iso.inv_hom_id_assoc,liftCycles_i]
    exact LinearMap.toSpanSingleton_one k _ z
  | succ n =>
    refine ⟨(atSucc K n).inv.hom z,?_⟩
    change ((atSucc K n).inv ≫ (atSucc K n).hom).hom z = z
    rw [Iso.inv_hom_id]; rfl

end GLCFoundations.FiniteSubcomplex
