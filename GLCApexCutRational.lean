import GLCApexCutFinal
import GLCMappingEdgeEquivalence

/-! A rank-two projection before the cut and a homotopy equivalence after it. -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
namespace GLCFoundations.ApexCut.Rational
open CoherentNerve CoherentNerve.Cocones
open FiniteSubcomplex.Poset (shape)
open scoped FieldStages.Weights
open FieldStages.Weights (ambient)
open FieldStages.Weights.Telescope.Idem.Rational (cube projection take pad H V idempotent)
open FieldStages.Weights.Telescope.Idem.Projector.Example
  (complex disk noise nullNoise readDisk)
open FieldStages.Weights.Telescope.Idem.Projector
abbrev interval {i j : Finset ℕ} (f : i ⟶ j) : (shape (Finset ℕ)) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

abbrev addDisk : cube ⟶ complex := biprod.inl
abbrev removeDisk : complex ⟶ cube := biprod.fst

def contraction : Homotopy (removeDisk ≫ addDisk) (𝟙 complex) := by
  simpa only [removeDisk,addDisk,noise,add_zero,biprod.total] using
    (Homotopy.refl (removeDisk ≫ addDisk)).add nullNoise.symm

def triangles : NerveEdge.InverseTriangles (edge addDisk) :=
  mappingInverseTriangles ℚ addDisk removeDisk (Homotopy.ofEq biprod.inl_fst) contraction

/-- Composite minus identity on the disk. Reversing the difference changes the sign. -/
theorem signed : Example.measure (removeDisk ≫ addDisk - 𝟙 complex) = -1 := by
  simp only [Example.measure,removeDisk,addDisk,Preadditive.comp_sub,Preadditive.sub_comp,← assoc,
    biprod.inr_fst,zero_comp,comp_id,biprod.inr_snd,zero_sub]
  conv_rhs => rw [← Example.read_id]
  simp [readDisk]

theorem noniso : ¬ IsIso addDisk := by
  intro h
  have e : removeDisk ≫ addDisk = 𝟙 complex := by
    apply (cancel_epi addDisk).mp
    rw [← assoc,addDisk,removeDisk,biprod.inl_fst,id_comp,comp_id]
  have z := signed
  rw [e,sub_self] at z
  simp [Example.measure,readDisk] at z

open HomologicalComplex in
theorem lost : ¬ IsIso (NerveEdge.edgeClass (edge projection)) := by
  intro p
  haveI : IsIso (homologyMap projection 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((quasiIso_iff _).mp ((fieldEdge_isIso_iff ℚ _).mp p) 0)
  have e : homologyMap projection 0 = 𝟙 _ := by
    apply (cancel_epi (homologyMap projection 0)).mp
    rw [← homologyMap_comp,idempotent,comp_id]
  have h : homologyMap projection 0 ≫ (H 3).hom = (H 3).hom ≫ take ≫ pad :=
    singleObjHomologySelfIso_hom_naturality _ _ (take ≫ pad)
  rw [e,id_comp] at h
  have q := (cancel_epi (H 3).hom).mp ((comp_id _).trans h)
  exact (one_ne_zero : (1 : ℚ) ≠ 0)
    (congrArg (fun f : V 3 ⟶ V 3 => f.hom ![0,0,1] 2) q)

abbrev cut : Finset ℕ := {0}
abbrev later : Finset ℕ := {0,1}

def level (a : Finset ℕ) : Fin 3 :=
  if 0 ∈ a then (if 1 ∈ a then 2 else 1) else 0

theorem inc : Monotone level := by
  intro a b h
  unfold level
  by_cases x : 0 ∈ a
  · rw [if_pos x,if_pos (h x)]
    by_cases y : 1 ∈ a
    · rw [if_pos y,if_pos (h y)]
    rw [if_neg y]
    split <;> decide
  rw [if_neg x]
  exact Fin.zero_le _

def classify : shape (Finset ℕ) ⟶ (Δ[2] : SSet.{1}) where
  app _ z := ULift.up (SimplexCategory.Hom.mk ⟨fun i => level (z.down.obj i),
    fun _ _ h => inc (leOfHom (z.down.map (homOfLE h)))⟩)
  naturality _ _ _ := rfl

abbrev face := CoherentNerve.triangle projection addDisk
abbrev diagram : shape (Finset ℕ) ⟶ ambient ℚ := classify ≫ SSet.yonedaEquiv.symm face

theorem readEdge {a b : Finset ℕ} (l : a ≤ b) (v : ⦋1⦌ ⟶ ⦋2⦌)
    (h : level a = v.toOrderHom 0) (r : level b = v.toOrderHom 1) :
    diagram.app _ (interval (homOfLE l)) = (ambient ℚ).map v.op face := by
  have e : classify.app _ (interval (homOfLE l)) = ULift.up v := by
    apply ULift.ext
    change (classify.app _ (interval (homOfLE l))).down = (v : ⦋1⦌ ⟶ ⦋2⦌)
    apply SimplexCategory.Hom.ext
    ext k : 2
    fin_cases k
    · exact h
    · exact r
  change (SSet.yonedaEquiv.symm face).app _ (classify.app _ _) = _
  rw [e]
  rfl

theorem before : diagram.app _ (interval (homOfLE (Finset.empty_subset cut))) =
    edge projection :=
  (readEdge _ (SimplexCategory.δ 2) rfl rfl).trans (triangle_faces projection addDisk).1

theorem beyond {a : Finset ℕ} (l : cut ≤ a) (h : 1 ∈ a) :
    diagram.app _ (interval (homOfLE l)) = edge addDisk := by
  refine (readEdge l (SimplexCategory.δ 0) rfl ?_).trans (triangle_faces projection addDisk).2.1
  unfold level
  rw [if_pos (l (show 0 ∈ cut by decide)),if_pos h]
  rfl


theorem regression :
    ¬ IsIso (NerveEdge.edgeClass
      (diagram.app _ (interval (homOfLE (Finset.empty_subset cut))))) ∧
    Nonempty (NerveEdge.InverseTriangles
      (diagram.app _ (interval (homOfLE (show cut ≤ later by decide))))) ∧
    ¬ IsIso addDisk ∧ Example.measure (removeDisk ≫ addDisk - 𝟙 complex) = -1 ∧
    ∃ z : ConeData (tail cut diagram) 0, IsColimitVertex _ z ∧
      ∃ x : ConeData diagram 0, (drop cut diagram).app _ x = z ∧
        x.tip = z.tip ∧ IsColimitVertex _ x := by
  letI : SSet.Quasicategory (ambient ℚ) := mappingNerve_quasicategory ℚ
  obtain ⟨z,h⟩ := Assembly.Union.Tower.lifted_colimit (tail cut diagram)
  rw [before,beyond _ (by decide)]
  exact ⟨lost,⟨triangles⟩,noniso,signed,z,h,realize cut diagram z h⟩

end GLCFoundations.ApexCut.Rational
