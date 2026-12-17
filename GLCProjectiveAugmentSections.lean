import GLCProjectiveAugmentOpen

/-! Sectionwise binary biproducts and a local exactness criterion. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
variable {X : TopCat.{u}} {F G : Ab X} {U V W : Opens X}

theorem sameOpen (F : Ab X) (e : U ≤ V) (h : V ≤ U) : Function.Bijective (res F e) := by
  have := le_antisymm e h
  subst V
  change Function.Bijective (F.val.map (𝟙 (op U)))
  rw [F.val.map_id]
  exact Function.bijective_id

def pair (F G : Ab X) (W : Opens X) : Sec (F ⊞ G) W ≃+ Sec F W × Sec G W where
  toFun s := (app biprod.fst W s, app biprod.snd W s)
  invFun x := app biprod.inl W x.1 + app biprod.inr W x.2
  left_inv s := congrArg (fun l : F ⊞ G ⟶ F ⊞ G => app l W s) biprod.total
  right_inv x := by
    apply Prod.ext
    · change app biprod.fst W (app biprod.inl W x.1 + app biprod.inr W x.2) = x.1
      rw [map_add]
      change app (biprod.inl ≫ biprod.fst : F ⟶ F) W x.1 +
        app (biprod.inr ≫ biprod.fst : G ⟶ F) W x.2 = x.1
      rw [biprod.inl_fst, biprod.inr_fst]
      exact add_zero _
    · change app biprod.snd W (app biprod.inl W x.1 + app biprod.inr W x.2) = x.2
      rw [map_add]
      change app (biprod.inl ≫ biprod.snd : F ⟶ G) W x.1 +
        app (biprod.inr ≫ biprod.snd : G ⟶ G) W x.2 = x.2
      rw [biprod.inl_snd, biprod.inr_snd]
      exact zero_add _
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

theorem injective_app (f : F ⟶ G) [Mono f] (U : Opens X) :
    Function.Injective (app f U) := by
  let E := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrp.{u} ⋙
    (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrp.{u}).obj (op U)
  exact (AddCommGrp.mono_iff_injective (E.map f)).mp (inferInstanceAs (Mono (E.map f)))

attribute [local instance] Types.instFunLike Types.instConcreteCategory in
theorem local_epi (f : F ⟶ G)
    (h : ∀ W : Opens X, ∀ x ∈ W, ∃ U : Opens X, x ∈ U ∧ U ≤ W ∧ Function.Surjective (app f U)) :
    Epi f := by
  apply (Sheaf.isLocallySurjective_iff_epi' AddCommGrp.{u} f).mp
  change TopCat.Presheaf.IsLocallySurjective (X := X) f.val
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro W t x hx
  obtain ⟨U, hu, e, q⟩ := h W x hx
  exact ⟨U, homOfLE e, q (res G e t), hu⟩

theorem exact_on_sections (S : ShortComplex (Ab X))
    (h : ∀ W, ∀ a : Sec S.X₂ W, app S.g W a = 0 → ∃ b, app S.f W b = a) :
    S.Exact := by
  rw [ShortComplex.exact_iff_epi_toCycles]
  apply local_epi
  intro W x hx
  refine ⟨W, hx, le_rfl, ?_⟩
  intro y
  obtain ⟨b, hb⟩ := h W (app S.iCycles W y)
    (congrArg (fun l : S.cycles ⟶ S.X₃ => app l W y) S.iCycles_g)
  refine ⟨b, injective_app S.iCycles W ?_⟩
  change app (S.toCycles ≫ S.iCycles) W b = _
  rwa [S.toCycles_i]

end
end GLC1.ProjectiveLine.Cartier.Augmentation
