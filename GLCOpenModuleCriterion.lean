import GLCSchemeModuleComposition
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Detecting an isomorphism after restriction to an open immersion

If M → j_* N is bijective on sections over opens inside the image of j,
its adjoint j^* M → N is an isomorphism. We prove the universal property
directly, using that all opens upstairs are inverse images.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback GLCSchemeModuleComposition
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCOpenModuleCriterion
noncomputable section
universe u
variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

private theorem exists_open (V : X.Opens) :
    ∃ U : Y.Opens, U ≤ j.opensRange ∧ j ⁻¹ᵁ U = V :=
  ⟨j ''ᵁ V, (j.image_le_image_of_le le_top).trans (j.image_top_eq_opensRange).le,
    j.preimage_image_eq V⟩

private theorem image_eq {U : Y.Opens} (h : U ≤ j.opensRange) : j ''ᵁ j ⁻¹ᵁ U = U :=
  (j.image_preimage_eq_opensRange_inter U).trans (inf_eq_right.mpr h)

variable {M : Y.Modules} {N L : X.Modules} (a : M ⟶ (push j).obj N)
  (ha : ∀ U : Y.Opens, U ≤ j.opensRange → Function.Bijective (a.val.app (op U)))
  (b : M ⟶ (push j).obj L)

include ha in
private theorem local_factor :
    ∃ g : ∀ V : X.Opens, N.val.obj (op V) ⟶ L.val.obj (op V),
      ∀ U : Y.Opens, U ≤ j.opensRange → ∀ x : M.val.obj (op U),
        g (j ⁻¹ᵁ U) (a.val.app (op U) x) = b.val.app (op U) x := by
  let F (V : X.Opens) := N.val.obj (op V) ⟶ L.val.obj (op V)
  have step (U : Y.Opens) (hu : U ≤ j.opensRange) :
      ∃ g : F (j ⁻¹ᵁ U), ∀ x, g (a.val.app (op U) x) = b.val.app (op U) x := by
    let e := Equiv.ofBijective _ (ha U hu)
    let f : N.val.obj (op (j ⁻¹ᵁ U)) → L.val.obj (op (j ⁻¹ᵁ U)) :=
      fun y => b.val.app (op U) (e.symm y)
    have hf (x) : f (a.val.app (op U) x) = b.val.app (op U) x :=
      congrArg (b.val.app (op U)) (e.symm_apply_apply x)
    refine ⟨ModuleCat.ofHom (show N.val.obj (op (j ⁻¹ᵁ U)) →ₗ[_] L.val.obj (op (j ⁻¹ᵁ U)) from
      { toFun := f, map_add' := ?_, map_smul' := ?_ }), hf⟩
    · intro x y
      obtain ⟨s, rfl⟩ := (ha U hu).2 x
      obtain ⟨t, rfl⟩ := (ha U hu).2 y
      rw [hf, hf]
      exact (congrArg f (map_add (a.val.app (op U)).hom s t).symm).trans
        ((hf _).trans (map_add (b.val.app (op U)).hom s t))
    · intro r x
      letI := j.isIso_app U hu
      obtain ⟨s, rfl⟩ := (ha U hu).2 x
      obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (j.app U)).2 r
      rw [hf]
      let c' : Y.ringCatSheaf.val.obj (op U) := c
      exact (congrArg f (map_smul (a.val.app (op U)).hom c' s).symm).trans
        ((hf _).trans (map_smul (b.val.app (op U)).hom c' s))
  choose l hl using step
  have lift (V : X.Opens) : ∃ g : F V, ∀ (U : Y.Opens) (hu : U ≤ j.opensRange)
      (e : V = j ⁻¹ᵁ U), e ▸ g = l U hu := by
    obtain ⟨W, hw, rfl⟩ := exists_open j V
    refine ⟨l W hw, fun U hu e => ?_⟩
    have h : W = U := (image_eq j hw).symm.trans
      ((congrArg (fun T => j ''ᵁ T) e).trans (image_eq j hu))
    subst U
    rfl
  choose g hg using lift
  refine ⟨g, fun U hu x => ?_⟩
  have eg : g (j ⁻¹ᵁ U) = l U hu := hg _ U hu rfl
  rw [eg]
  exact hl U hu x

include ha in
private theorem factor_unique (f g : N ⟶ L)
    (h : a ≫ (push j).map f = a ≫ (push j).map g) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨V⟩
  obtain ⟨U, hu, rfl⟩ := exists_open j V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (ha U hu).2 y
  exact congrArg (fun l : M ⟶ (push j).obj L => l.val.app (op U) x) h

include ha in
private theorem factor_exists : ∃ f : N ⟶ L, a ≫ (push j).map f = b := by
  obtain ⟨g, hg⟩ := local_factor j a ha b
  have nat {V W : X.Opens} (i : W ⟶ V) (s : N.val.obj (op V)) :
      g W (N.val.map i.op s) = L.val.map i.op (g V s) := by
    obtain ⟨U, hu, rfl⟩ := exists_open j V
    obtain ⟨T, ht, rfl⟩ := exists_open j W
    have hi : T ≤ U := by
      simpa only [image_eq j hu, image_eq j ht] using j.image_le_image_of_le i.le
    let d := (homOfLE hi).op
    obtain ⟨x, rfl⟩ := (ha U hu).2 s
    exact (congrArg (fun t => g (j ⁻¹ᵁ T) t)
      (PresheafOfModules.naturality_apply a.val d x).symm).trans
      ((hg T ht _).trans ((PresheafOfModules.naturality_apply b.val d x).trans
        (congrArg (fun y => L.val.map i.op y) (hg U hu x).symm)))
  let f : N ⟶ L := ⟨{ app := fun V => g V.unop,
                       naturality := by
                         intro V W i
                         apply ModuleCat.hom_ext
                         apply LinearMap.ext
                         exact fun x => nat i.unop x }⟩
  refine ⟨f, ?_⟩
  have localEq (U : Y.Opens) (hu : U ≤ j.opensRange) :
      (a ≫ (push j).map f).val.app (op U) = b.val.app (op U) :=
    ModuleCat.hom_ext (LinearMap.ext (hg U hu))
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let V := j ''ᵁ j ⁻¹ᵁ U
  let i : V ⟶ U := homOfLE ((j.image_preimage_eq_opensRange_inter U).le.trans inf_le_right)
  have hV : V ≤ j.opensRange := (j.image_preimage_eq_opensRange_inter U).le.trans inf_le_left
  have inj {S T : X.Opens} (i : T ⟶ S) (h : T = S) :
      Function.Injective (L.val.map i.op) := by
    subst T
    have hi : i.op = 𝟙 _ := Subsingleton.elim _ _
    rw [hi, L.val.map_id]
    exact fun _ _ h => h
  apply inj ((TopologicalSpace.Opens.map j.base).map i) (j.preimage_image_eq _)
  exact (PresheafOfModules.naturality_apply (a ≫ (push j).map f).val i.op x).symm.trans
    ((CategoryTheory.congr_fun (localEq V hV) (M.val.map i.op x)).trans
      (PresheafOfModules.naturality_apply b.val i.op x))

include ha in
/-- Bijectivity on opens in the image makes the adjoint an isomorphism. -/
theorem isIso_adjoint : IsIso (((schemeAdj j).homEquiv M N).symm a) := by
  apply isIso_of_coyoneda_map_bijective
  intro T
  let E := (schemeAdj j).homEquiv M T
  have h (g : N ⟶ T) : E (((schemeAdj j).homEquiv M N).symm a ≫ g) = a ≫ (push j).map g := by
    unfold E
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  constructor
  · intro g g' hgg
    exact factor_unique j a ha g g' ((h g).symm.trans ((congrArg E hgg).trans (h g')))
  · intro b
    obtain ⟨g, hg⟩ := factor_exists j a ha (E b)
    exact ⟨g, E.injective ((h g).trans hg)⟩

end
end GLCOpenModuleCriterion
