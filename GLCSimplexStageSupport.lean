import GLCStageTest

/-! # Simultaneous finite support for cochains and good truncation -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "M" => Mod k
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Mapping
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}

abbrev inc (s : Finset (vectors X)) : (stages X).obj s ⟶ model X :=
  (splitCocone X).ι.app s

abbrev cut (s : Finset (vectors X)) : model X ⟶ (stages X).obj s :=
  retract _ (fieldBasisCofanIsColimit (basis X)) s

abbrev chains (A : CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingInTarget k A ⋙ tr

abbrev maps (A : CochainComplex (ModuleCat.{u} k) ℤ) :=
  chains A ⋙ Abelian.DoldKan.Γ

theorem maps_push (f : B ⟶ X) :
    (maps A).map f = FiberCone.push k A f :=
  (FiberCone.push_eq k A f).symm

/-- At cochain degree d, regrade the source terms by j ↦ j - d.
The one finite stage obtained this way fixes all coordinates. -/
theorem cochain_support (a : BoundedFiniteFieldGrading A.X) {d : ℤ}
    (z : Cochain A (model X) d) :
    ∃ s, ((postcompose (R := k) (F := A) (cut X s ≫ inc X s)).f d).hom z = z := by
  let L := zeroDifferentialComplex (fun j => A.X (-d+j))
  have b : BoundedFiniteFieldGrading L.X := PerfectNerve.translate a (-d)
  let v : L ⟶ model X := {
    f := fun j => z.v (-d+j) j (by omega)
    comm' := fun i j _ => by
      change _ ≫ 0 = 0 ≫ _
      rw [comp_zero,zero_comp] }
  obtain ⟨s,g,r⟩ := factor_bounded X b v
  have l : inc X s ≫ cut X s = 𝟙 _ := split _ (fieldBasisCofanIsColimit (basis X)) _
  have t : v ≫ (cut X s ≫ inc X s) = v := by
    change g ≫ inc X s = v at r
    rw [← r,assoc,← assoc (inc X s),l,id_comp]
  refine ⟨s,?_⟩
  change z.comp (Cochain.ofHom _) (add_zero d) = z
  apply Cochain.ext
  intro i j hij
  have ei : i = -d+j := by omega
  subst i
  rw [Cochain.comp_zero_cochain_v,Cochain.ofHom_v]
  exact congrArg (fun m : L ⟶ model X => m.f j) t

/-- Project by a chain map. Injectivity of the readout includes the
cycle submodule in degree zero, so the lift preserves its equation. -/
theorem chain_factor (a : BoundedFiniteFieldGrading A.X) (n : ℕ)
    (x : ((chains A).obj (model X)).X n) :
    ∃ s, ∃ y : ((chains A).obj ((stages X).obj s)).X n,
      (((chains A).map (inc X s)).f n).hom y = x := by
  let K := linearHomComplex k A (model X)
  obtain ⟨s,h⟩ := cochain_support X a ((read K n).hom x)
  refine ⟨s,(((chains A).map (cut X s)).f n).hom x,?_⟩
  have e := congrArg (fun f => ModuleCat.Hom.hom (HomologicalComplex.Hom.f f n) x)
    ((chains A).map_comp (cut X s) (inc X s)).symm
  refine e.trans ?_
  apply (ModuleCat.mono_iff_injective (read K n)).mp inferInstance
  have t := read_map (postcompose (R := k) (F := A) (cut X s ≫ inc X s)) n
  exact (congrArg (fun f => ModuleCat.Hom.hom f x) t).trans h

end Mapping
end GLCFoundations.FieldStages
