import GLCIdemImage
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k}
open HomologicalComplex
namespace Rational

abbrev V (n : ℕ) := ModuleCat.of ℚ (Fin n → ℚ)
abbrev atZero := HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0
abbrev cube := atZero.obj (V 3)
abbrev plane := atZero.obj (V 2)

def take : V 3 ⟶ V 2 := ModuleCat.ofHom {
  toFun := fun x i => x i.castSucc
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

def pad : V 2 ⟶ V 3 := ModuleCat.ofHom {
  toFun := fun x => ![x 0,x 1,0]
  map_add' := by
    intro x y
    funext i
    fin_cases i
    · rfl
    · rfl
    exact (zero_add (0 : ℚ)).symm
  map_smul' := by
    intro c x
    funext i
    fin_cases i
    · rfl
    · rfl
    exact (smul_zero c).symm }

theorem retract : pad ≫ take = 𝟙 _ := by
  ext x i
  fin_cases i <;> rfl

abbrev projection : cube ⟶ cube := atZero.map (take ≫ pad)

def split : Splitting projection plane where
  π := atZero.map take
  ι := atZero.map pad
  proj := (atZero.map_comp _ _).symm
  section_eq := by rw [← atZero.map_comp,retract,atZero.map_id]

theorem idempotent : projection ≫ projection = projection := split.idem

abbrev H (n : ℕ) := singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (V n)
abbrev codomain := split.cohomology 0 ≪≫ H 2
abbrev onHead : V 3 ⟶ (tel projection).homology 0 :=
  (H 3).inv ≫ homologyMap (headMap projection) 0

theorem head_eq : onHead ≫ codomain.hom = take := by
  change ((H 3).inv ≫ homologyMap (legMap (repeatMap projection) 0) 0) ≫
    (split.cohomology 0).hom ≫ (H 2).hom = _
  rw [assoc,← assoc (homologyMap _ _),split.stage_cohomology]
  have e : homologyMap split.π 0 ≫ (H 2).hom = (H 3).hom ≫ take :=
    singleObjHomologySelfIso_hom_naturality _ _ take
  rw [e,Iso.inv_hom_id_assoc]

theorem projected : pad ≫ onHead = codomain.inv := by
  apply (cancel_mono codomain.hom).mp
  rw [assoc,head_eq,retract,Iso.inv_hom_id]

theorem dimension : Module.finrank ℚ ((tel projection).homology 0) = 2 := by
  rw [codomain.toLinearEquiv.finrank_eq]
  exact (Module.finrank_pi (R := ℚ) (ι := Fin 2)).trans (Fintype.card_fin _)

theorem read_head (x : Fin 3 → ℚ) :
    codomain.hom.hom (onHead.hom x) = ![x 0,x 1] := by
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom head_eq) x
  refine e.trans ?_
  funext i
  fin_cases i <;> rfl

end Rational
end GLCFoundations.FieldStages.Weights.Telescope.Idem
