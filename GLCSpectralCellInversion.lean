import GLCSpectralFiniteCells

/-!
# What the period map detects for functors preserving cone triangles

For such functors, inverting s is equivalent to killing all finite
constructions, hence also to inverting all maps with a cone of that
form. The factorizations below are ordinary categorical factorizations.
No exactness assertion about the intermediate localization is made.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}

open CategoryTheory.Limits CategoryTheory.Pretriangulated
universe v w
section
variable {D : Type v} [Category.{w} D] {F : DG k ⥤ D}

theorem factors_iff (W : MorphismProperty (DG k)) :
    (∃ G : W.Localization ⥤ D, Nonempty (W.Q ⋙ G ≅ F)) ↔ W.IsInvertedBy F := by
  constructor
  · rintro ⟨G,⟨e⟩⟩ A B f hf
    haveI := Localization.inverts W.Q W _ hf
    have he : F.map f = e.inv.app A ≫ G.map (W.Q.map f) ≫ e.hom.app B := by
      rw [← Functor.comp_map,e.hom.naturality,← Category.assoc,e.inv_hom_id_app,Category.id_comp]
    rw [he]
    infer_instance
  · exact fun hw => ⟨Localization.lift F hw W.Q,⟨Localization.fac F hw W.Q⟩⟩

theorem factors_unique (W : MorphismProperty (DG k)) (G H : W.Localization ⥤ D)
    (e : W.Q ⋙ G ≅ F) (d : W.Q ⋙ H ≅ F) :
    ∃! t : G ⟶ H, ∀ A, t.app (W.Q.obj A) = e.hom.app A ≫ d.inv.app A := by
  letI : Localization.Lifting W.Q W F G := ⟨e⟩
  letI : Localization.Lifting W.Q W F H := ⟨d⟩
  refine ⟨Localization.liftNatTrans W.Q W F F G H (𝟙 F),?_,?_⟩
  · intro A
    rw [Localization.liftNatTrans_app,NatTrans.id_app,Category.id_comp]
    rfl
  · intro t ht
    apply Localization.natTrans_ext W.Q W
    intro A
    rw [ht,Localization.liftNatTrans_app,NatTrans.id_app,Category.id_comp]
    rfl

end

variable {D : Type v} [Category.{w} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]

def cellSystem (K : Type u) [Field K] : MorphismProperty (DG K) :=
  fun _ _ f => qis K f ∨ FiniteConstruction (dgCone f)

variable {F : DG k ⥤ D} (h : ConeRealization F)

omit [HasZeroObject D] [HasShift D ℤ] [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D] in
theorem derived_retract_zero (hq : (qis k).IsInvertedBy F)
    (r : Retract ((qis k).Q.obj X) ((qis k).Q.obj Y)) (hy : IsZero (F.obj Y)) :
    IsZero (F.obj X) := by
  let e := Localization.fac F hq (qis k).Q
  let s := r.map (Localization.lift F hq (qis k).Q)
  apply IsZero.of_iso _ (e.symm.app X)
  rw [IsZero.iff_id_eq_zero,Functor.comp_obj,← s.retract]
  have hz := hy.of_iso (e.app Y)
  rw [Functor.comp_obj] at hz
  rw [hz.eq_of_tgt s.i 0,zero_comp]

include h

theorem finite_zero (ha : IsZero (F.obj (regular k))) (hc : FiniteConstruction X) :
    IsZero (F.obj X) := by
  induction hc with
  | free => exact ha
  | shift n _ ih => exact (translate_zero_iff h n _).mpr ih
  | cone f _ _ ih₁ ih₂ => exact cone_zero h f ih₁ ih₂
  | retract r _ ih => exact derived_retract_zero h.inverts r ih

theorem filtration_retract_zero {n : ℕ} (hc : CellFiltration n Y)
    (r : Retract ((qis k).Q.obj X) ((qis k).Q.obj Y))
    (hfree : ∀ i : ℤ, IsZero (F.obj (translated i (regular k)))) : IsZero (F.obj X) :=
  finite_zero h ((translate_zero_iff h 0 _).mp (hfree 0)) (.retract r (filtration_finite hc))

theorem period_iff_finite :
    IsIso (F.map (periodMap k)) ↔ ∀ A : DG k, FiniteConstruction A → IsZero (F.obj A) :=
  (period_iff_free h).trans ⟨fun hz _ => finite_zero h hz,fun H => H _ .free⟩

theorem period_iff_cellSystem :
    IsIso (F.map (periodMap k)) ↔ (cellSystem k).IsInvertedBy F := by
  constructor
  · intro hs X Y f hf
    rcases hf with hq|hc
    · exact h.inverts _ hq
    · exact (cone_zero_iff h f).mp ((period_iff_finite h).mp hs _ hc)
  · exact fun H => H _ (Or.inr (periodCone_finite k))

theorem systems_agree :
    (periodSystem k).IsInvertedBy F ↔ (cellSystem k).IsInvertedBy F :=
  (periodSystem_iff_free h).trans ((period_iff_free h).symm.trans (period_iff_cellSystem h))

theorem factors_iff_free :
    (∃ G : (periodSystem k).Localization ⥤ D, Nonempty ((periodSystem k).Q ⋙ G ≅ F)) ↔
      ∀ i : ℤ, IsZero (F.obj (translated i (regular k))) :=
  (factors_iff _).trans ((periodSystem_iff_free h).trans
    ((period_iff_free h).symm.trans (period_iff_shifts h)))

theorem factors_iff_cells :
    (∃ G : (cellSystem k).Localization ⥤ D, Nonempty ((cellSystem k).Q ⋙ G ≅ F)) ↔
      ∀ A : DG k, FiniteConstruction A → IsZero (F.obj A) :=
  (factors_iff _).trans ((period_iff_cellSystem h).symm.trans (period_iff_finite h))

end
end GLCSpectral
