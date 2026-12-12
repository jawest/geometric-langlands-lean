import GLCDgStrictCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Mapping into an ambient cone

For a chain map `φ : F ⟶ G`, mapping from `K` into its cone gives the cone of
postcomposition by `φ` on the full linear mapping complexes. In degree `n`
the coordinates are a degree `n+1` cochain to `F` and a degree `n` cochain to
`G`. The differential sends `(a, b)` to `(-δa, φ ∘ a + δb)`. We use Mathlib's
actual cones on both sides and compare their differentials in these coordinates.
The construction is contravariantly natural in `K`. With binary biproducts
it is also natural in strictly commuting squares of target arrows.
All comparisons take place before localization.
-/

open CategoryTheory CochainComplex CochainComplex.HomComplex
open HomologicalComplex

set_option warningAsError true
universe r v u

namespace GLCFoundations

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type r) [Ring R] [Linear R A]
variable (K : CochainComplex A ℤ) {F G : CochainComplex A ℤ}
variable (φ : F ⟶ G) [HasHomotopyCofiber φ]

/-- Postcompose with the two graded projections. The inverse uses the two inclusions. -/
noncomputable def linearHomConeCoords (n : ℤ) :
    Cochain K (mappingCone φ) n ≃ₗ[R] Cochain K F (n + 1) × Cochain K G n where
  toFun z := (z.comp (mappingCone.fst φ).1 rfl, z.comp (mappingCone.snd φ) (add_zero n))
  invFun ab := mappingCone.liftCochain φ ab.1 ab.2 rfl
  left_inv z := by
    apply (mappingCone.ext_cochain_to_iff φ n (n + 1) rfl).mpr
    simp only [mappingCone.liftCochain_fst, mappingCone.liftCochain_snd, and_self]
  right_inv ab := by
    simp only [mappingCone.liftCochain_fst, mappingCone.liftCochain_snd, Prod.mk.eta]
  map_add' z w := Prod.ext (Cochain.add_comp z w _ rfl) (Cochain.add_comp z w _ (add_zero n))
  map_smul' c z := Prod.ext (Cochain.smul_comp c z _ rfl) (Cochain.smul_comp c z _ (add_zero n))

/-- The shifted first coordinate contributes a minus sign. The second includes
postcomposition by `φ` in addition to its own Hom differential. -/
theorem linearHomCone_differential {n m p : ℤ} (hn : n + 1 = m) (hm : m + 1 = p)
    (a : Cochain K F m) (b : Cochain K G n) :
    δ n m (mappingCone.liftCochain φ a b hn) =
      mappingCone.liftCochain φ (-(δ m p a))
        (a.comp (Cochain.ofHom φ) (add_zero _) + δ n m b) hm := by
  rw [mappingCone.δ_liftCochain φ a b hn p hm, add_comm (δ n _ b)]
  unfold mappingCone.liftCochain
  rw [Cochain.neg_comp]

section Modules
variable {M N : CochainComplex (ModuleCat.{v} R) ℤ} (ψ : M ⟶ N)

/-- Coordinates of a cone of module complexes, ordered by the two projections. -/
noncomputable def moduleConeCoords (n : ℤ) :
    (mappingCone ψ).X n ≃ₗ[R] (M.X (n + 1) × N.X n) where
  toFun z := (((mappingCone.fst ψ).1.v n (n + 1) rfl).hom z,
    ((mappingCone.snd ψ).v n n (add_zero n)).hom z)
  invFun ab := ((mappingCone.inl ψ).v (n + 1) n (by omega)).hom ab.1 +
    ((mappingCone.inr ψ).f n).hom ab.2
  left_inv z := congrArg (fun f => f.hom z) (mappingCone.id_X ψ n (n + 1) rfl)
  right_inv ab := by
    apply Prod.ext
    · dsimp only
      rw [map_add]
      exact (congrArg₂ (· + ·)
        (congrArg (fun f => f.hom ab.1) (mappingCone.inl_v_fst_v ψ (n + 1) n rfl))
        (congrArg (fun f => f.hom ab.2) (mappingCone.inr_f_fst_v ψ n (n + 1) rfl))).trans
          (add_zero ab.1)
    · dsimp only
      rw [map_add]
      exact (congrArg₂ (· + ·)
        (congrArg (fun f => f.hom ab.1) (mappingCone.inl_v_snd_v ψ (n + 1) n (by omega)))
        (congrArg (fun f => f.hom ab.2) (mappingCone.inr_f_snd_v ψ n))).trans
          (zero_add ab.2)
  map_add' z w := Prod.ext (map_add _ z w) (map_add _ z w)
  map_smul' c z := Prod.ext (map_smul _ c z) (map_smul _ c z)

/-- The differential in module cone coordinates. -/
theorem moduleConeCoords_d (n : ℤ) (z : (mappingCone ψ).X n) :
    moduleConeCoords R ψ (n + 1) (((mappingCone ψ).d n (n + 1)).hom z) =
      (-((M.d (n + 1) (n + 1 + 1)).hom (moduleConeCoords R ψ n z).1),
        (ψ.f (n + 1)).hom (moduleConeCoords R ψ n z).1 +
          (N.d n (n + 1)).hom (moduleConeCoords R ψ n z).2) := by
  apply Prod.ext
  · have h := congrArg (fun f => f.hom z)
      (mappingCone.d_fst_v ψ n (n + 1) (n + 1 + 1) rfl rfl)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_neg, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg] at h
    exact h
  · exact congrArg (fun f => f.hom z) (mappingCone.d_snd_v ψ n (n + 1) rfl)

end Modules

local notation "P" => postcompose (R := R) (F := K) φ

private noncomputable def coneToHomEquiv (n : ℤ) :
    (mappingCone P).X n ≃ₗ[R] Cochain K (mappingCone φ) n :=
  (moduleConeCoords R P n).trans (linearHomConeCoords R K φ n).symm

private theorem coneToHomEquiv_comm (n : ℤ) (z : (mappingCone P).X n) :
    δ n (n + 1) (coneToHomEquiv R K φ n z) =
      coneToHomEquiv R K φ (n + 1) (((mappingCone P).d n (n + 1)).hom z) := by
  unfold coneToHomEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, moduleConeCoords_d]
  exact linearHomCone_differential K φ (n := n) rfl rfl _ _

/-- Mapping from any complex into the cone gives the cone of postcomposition
as an isomorphism of complexes of `R`-modules. -/
noncomputable def linearHomTargetConeIso :
    linearHomComplex R K (mappingCone φ) ≅ mappingCone P :=
  (HomologicalComplex.Hom.isoOfComponents
    (C₁ := mappingCone P) (C₂ := linearHomComplex R K (mappingCone φ))
    (fun n => (coneToHomEquiv R K φ n).toModuleIso) (by
      rintro n _ rfl
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact coneToHomEquiv_comm R K φ n)).symm

/-- Both projections of the image are the corresponding graded composites. -/
theorem linearHomTargetConeIso_apply (n : ℤ) (z : Cochain K (mappingCone φ) n) :
    let y := ((linearHomTargetConeIso R K φ).hom.f n).hom z
    (((mappingCone.fst P).1.v n (n + 1) rfl).hom y,
      ((mappingCone.snd P).v n n (add_zero n)).hom y) =
      (z.comp (mappingCone.fst φ).1 rfl, z.comp (mappingCone.snd φ) (add_zero n)) := by
  exact (moduleConeCoords R P n).apply_symm_apply (linearHomConeCoords R K φ n z)

/-- The inverse reassembles a cochain from the two projections of a module cone element. -/
theorem linearHomTargetConeIso_inv_apply (n : ℤ) (y : (mappingCone P).X n) :
    ((linearHomTargetConeIso R K φ).inv.f n).hom y =
      mappingCone.liftCochain φ
        (((mappingCone.fst P).1.v n (n + 1) rfl).hom y)
        (((mappingCone.snd P).v n n (add_zero n)).hom y) rfl := rfl

section Map

variable {B : Type*} [Category B] [Preadditive B] [Limits.HasBinaryBiproducts B]
variable {M N M' N' : CochainComplex B ℤ}
variable (ψ : M ⟶ N) (ψ' : M' ⟶ N') (a : M ⟶ M') (b : N ⟶ N') (h : ψ ≫ b = a ≫ ψ')

/-- The shifted projection sees the left side of a square, one degree higher. -/
theorem coneMap_fst (n : ℤ) :
    (mappingCone.map ψ ψ' a b h).f n ≫ (mappingCone.fst ψ').1.v n (n + 1) rfl =
      (mappingCone.fst ψ).1.v n (n + 1) rfl ≫ a.f (n + 1) := by
  apply mappingCone.ext_from ψ (n + 1) n rfl <;>
    simp [mappingCone.map]

/-- The unshifted projection sees the right side in the same degree. -/
theorem coneMap_snd (n : ℤ) :
    (mappingCone.map ψ ψ' a b h).f n ≫ (mappingCone.snd ψ').v n n (add_zero n) =
      (mappingCone.snd ψ).v n n (add_zero n) ≫ b.f n := by
  apply mappingCone.ext_from ψ (n + 1) n rfl <;>
    simp [mappingCone.map]

end Map

/-- A source map acts on the cone by the square of precomposition maps. -/
theorem linearHomTargetConeIso_naturality_source {L : CochainComplex A ℤ} (u : L ⟶ K) :
    precompose (R := R) u ≫ (linearHomTargetConeIso R L φ).hom =
      (linearHomTargetConeIso R K φ).hom ≫
        mappingCone.map P (postcompose (R := R) (F := L) φ)
          (precompose u) (precompose u) (precompose_postcompose u φ).symm := by
  ext1 n
  apply mappingCone.ext_to _ n (n + 1) rfl
  · simp only [HomologicalComplex.comp_f, Category.assoc, coneMap_fst]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hl := congrArg Prod.fst (linearHomTargetConeIso_apply R L φ n
      (((precompose (R := R) (G := mappingCone φ) u).f n).hom z))
    have hr := congrArg Prod.fst (linearHomTargetConeIso_apply R K φ n z)
    dsimp only at hl hr
    rw [hl, hr]
    exact Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom u) z (mappingCone.fst φ).1 rfl
  · simp only [HomologicalComplex.comp_f, Category.assoc, coneMap_snd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hl := congrArg Prod.snd (linearHomTargetConeIso_apply R L φ n
      (((precompose (R := R) (G := mappingCone φ) u).f n).hom z))
    have hr := congrArg Prod.snd (linearHomTargetConeIso_apply R K φ n z)
    dsimp only at hl hr
    rw [hl, hr]
    exact Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom u) z
      (mappingCone.snd φ) (add_zero n)

/-- Take the cone of the identity twice. In the inner cone the degree −1 inclusion
`a` has differential `b`. In the outer cone the degree −2 input `(a, 0)` has
differential `(-b, a)`. Projecting back to the field distinguishes the two signs. -/
theorem linearHomCone_signed_test (k : Type u) [Field k] [CharZero k] :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of k k)
    let T := mappingCone (𝟙 W)
    let a := mappingCone.inl (𝟙 W)
    let b := Cochain.ofHom (mappingCone.inr (𝟙 W))
    let z := mappingCone.liftCochain (𝟙 T) a (0 : Cochain W T (-2)) rfl
    linearHomConeCoords k W (𝟙 T) (-1) (δ (-2) (-1) z) = (-b, a) ∧
      linearHomConeCoords k W (𝟙 T) (-1) (δ (-2) (-1) z) ≠ (b, a) := by
  intro W T a b z
  have hz : δ (-2) (-1) z = mappingCone.liftCochain (𝟙 T) (-b) a rfl := by
    have h := linearHomCone_differential W (𝟙 T) (n := -2) (m := -1) (p := 0) rfl rfl a 0
    change δ (-2) (-1) z =
      mappingCone.liftCochain (𝟙 T) (-δ (-1) 0 a)
        (a.comp (Cochain.ofHom (𝟙 T)) (add_zero _) + δ (-2) (-1) 0) rfl at h
    have ha : δ (-1) 0 a = b := by
      dsimp only [a, b]
      rw [mappingCone.δ_inl, Category.id_comp]
    rwa [ha, Cochain.comp_id, δ_zero, add_zero] at h
  have he : linearHomConeCoords k W (𝟙 T) (-1) (δ (-2) (-1) z) = (-b, a) := by
    rw [hz]
    exact (linearHomConeCoords k W (𝟙 T) (-1)).apply_symm_apply (-b, a)
  refine ⟨he, fun h => ?_⟩
  have hneg : -b = b := congrArg Prod.fst (he.symm.trans h)
  have hproj := congrArg (fun x : Cochain W T 0 =>
    x.comp (mappingCone.snd (𝟙 W)) (zero_add 0)) hneg
  simp only [b, Cochain.neg_comp, mappingCone.inr_snd] at hproj
  have h0 := Cochain.congr_v hproj 0 0 (add_zero 0)
  rw [Cochain.neg_v, Cochain.ofHom_v, HomologicalComplex.id_f] at h0
  have bad : -(1 : k) = 1 := congrArg (fun f => f.hom (1 : k)) h0
  exact one_ne_zero (CharZero.neg_eq_self_iff.mp bad)

section Target

variable [Limits.HasBinaryBiproducts A] {F' G' : CochainComplex A ℤ}
variable (φ₁ : F ⟶ G) (φ₂ : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
  (h : φ₁ ≫ b = a ≫ φ₂)

local notation "Cmap" => mappingCone.map φ₁ φ₂ a b h

/-- Each graded coordinate is taken to its postcomposition along the square. -/
theorem linearHomConeCoords_map (n : ℤ) (z : Cochain K (mappingCone φ₁) n) :
    linearHomConeCoords R K φ₂ n (z.comp (Cochain.ofHom Cmap) (add_zero n)) =
      (((linearHomConeCoords R K φ₁ n z).1).comp (Cochain.ofHom a) (add_zero _),
       ((linearHomConeCoords R K φ₁ n z).2).comp (Cochain.ofHom b) (add_zero _)) := by
  have hf : (Cochain.ofHom Cmap).comp (mappingCone.fst φ₂).1 (zero_add 1) =
      (mappingCone.fst φ₁).1.comp (Cochain.ofHom a) (add_zero 1) := by
    apply Cochain.ext
    rintro i _ rfl
    rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
      Cochain.ofHom_v, Cochain.ofHom_v]
    exact coneMap_fst φ₁ φ₂ a b h i
  have hs : (Cochain.ofHom Cmap).comp (mappingCone.snd φ₂) (zero_add 0) =
      (mappingCone.snd φ₁).comp (Cochain.ofHom b) (add_zero 0) := by
    apply Cochain.ext₀
    intro i
    rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
      Cochain.ofHom_v, Cochain.ofHom_v]
    exact coneMap_snd φ₁ φ₂ a b h i
  apply Prod.ext
  · change (z.comp (Cochain.ofHom Cmap) (add_zero n)).comp (mappingCone.fst φ₂).1 rfl =
      (z.comp (mappingCone.fst φ₁).1 rfl).comp (Cochain.ofHom a) (add_zero _)
    rw [Cochain.comp_assoc_of_second_is_zero_cochain, hf,
      Cochain.comp_assoc_of_third_is_zero_cochain]
  · change (z.comp (Cochain.ofHom Cmap) (add_zero n)).comp (mappingCone.snd φ₂) (add_zero n) =
      (z.comp (mappingCone.snd φ₁) (add_zero n)).comp (Cochain.ofHom b) (add_zero n)
    rw [Cochain.comp_assoc_of_second_is_zero_cochain, hs,
      Cochain.comp_assoc_of_third_is_zero_cochain]

omit [Limits.HasBinaryBiproducts A] in
include h in
/-- Postcomposition transports a strictly commuting square to the mapping complexes. -/
theorem postcompose_square :
    postcompose (R := R) (F := K) φ₁ ≫ postcompose b =
      postcompose a ≫ postcompose φ₂ := by
  rw [← postcompose_comp, h, postcompose_comp]

/-- The chain comparison is natural in a commutative square of target arrows. -/
theorem linearHomTargetConeIso_naturality_target :
    postcompose (R := R) (F := K) Cmap ≫ (linearHomTargetConeIso R K φ₂).hom =
      (linearHomTargetConeIso R K φ₁).hom ≫
        mappingCone.map (postcompose φ₁) (postcompose φ₂)
          (postcompose a) (postcompose b) (postcompose_square R K φ₁ φ₂ a b h) := by
  ext1 n
  apply mappingCone.ext_to _ n (n + 1) rfl
  · simp only [HomologicalComplex.comp_f, Category.assoc, coneMap_fst]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hl := congrArg Prod.fst (linearHomTargetConeIso_apply R K φ₂ n
      (((postcompose (R := R) (F := K) Cmap).f n).hom z))
    have hr := congrArg Prod.fst (linearHomTargetConeIso_apply R K φ₁ n z)
    dsimp only at hl hr
    rw [hl, hr]
    exact congrArg Prod.fst (linearHomConeCoords_map R K φ₁ φ₂ a b h n z)
  · simp only [HomologicalComplex.comp_f, Category.assoc, coneMap_snd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hl := congrArg Prod.snd (linearHomTargetConeIso_apply R K φ₂ n
      (((postcompose (R := R) (F := K) Cmap).f n).hom z))
    have hr := congrArg Prod.snd (linearHomTargetConeIso_apply R K φ₁ n z)
    dsimp only at hl hr
    rw [hl, hr]
    exact congrArg Prod.snd (linearHomConeCoords_map R K φ₁ φ₂ a b h n z)

/-- Compute the two projections after the square of postcomposition maps
acts on the cone of modules, in every integer degree. -/
theorem linearHomTargetConeIso_map_apply (n : ℤ) (z : Cochain K (mappingCone φ₁) n) :
    let ψ := postcompose (R := R) (F := K) φ₂
    let y := ((linearHomTargetConeIso R K φ₁).hom.f n).hom z
    let y' := ((mappingCone.map (postcompose φ₁) ψ (postcompose a) (postcompose b)
      (postcompose_square R K φ₁ φ₂ a b h)).f n).hom y
    (((mappingCone.fst ψ).1.v n (n + 1) rfl).hom y',
      ((mappingCone.snd ψ).v n n (add_zero n)).hom y') =
      (((linearHomConeCoords R K φ₁ n z).1).comp (Cochain.ofHom a) (add_zero _),
       ((linearHomConeCoords R K φ₁ n z).2).comp (Cochain.ofHom b) (add_zero _)) := by
  intro ψ y y'
  have e := congrArg (fun f => (f.f n).hom z)
    (linearHomTargetConeIso_naturality_target R K φ₁ φ₂ a b h)
  change ((linearHomTargetConeIso R K φ₂).hom.f n).hom
    (z.comp (Cochain.ofHom Cmap) (add_zero n)) = y' at e
  rw [← e]
  exact (linearHomTargetConeIso_apply R K φ₂ n
    (z.comp (Cochain.ofHom Cmap) (add_zero n))).trans
      (linearHomConeCoords_map R K φ₁ φ₂ a b h n z)

end Target

section Arrow

/-- The actual cone as a functor on chain maps and strictly commuting squares. -/
noncomputable def cochainConeFunctor (B : Type*) [Category B] [Preadditive B]
    [Limits.HasBinaryBiproducts B] :
    Arrow (CochainComplex B ℤ) ⥤ CochainComplex B ℤ where
  obj f := mappingCone f.hom
  map {f g} s := mappingCone.map f.hom g.hom s.left s.right (Arrow.w s).symm
  map_id f := mappingCone.map_id f.hom
  map_comp {f g j} s t :=
    mappingCone.map_comp f.hom g.hom j.hom s.left s.right (Arrow.w s).symm t.left t.right
      (Arrow.w t).symm

variable [Limits.HasBinaryBiproducts A]

/-- Computing the cone before or after mapping from `K` gives naturally
isomorphic functors on the category of arrows of cochain complexes. -/
noncomputable def linearHomTargetConeNatIso :
    cochainConeFunctor A ⋙ mappingInTarget R K ≅
      (mappingInTarget R K).mapArrow ⋙ cochainConeFunctor (ModuleCat.{v} R) :=
  NatIso.ofComponents (fun f => linearHomTargetConeIso R K f.hom) (by
    intro f g s
    exact linearHomTargetConeIso_naturality_target R K f.hom g.hom s.left s.right (Arrow.w s).symm)

end Arrow

/-- On `T = Cone(𝟙 W)`, use the square from `𝟙 T` to `-𝟙 T` with sides
`-𝟙 T` and `𝟙 T`. After comparison, the degree −1 differential of the earlier
degree −2 test maps from `(-b,a)` to `(b,a)`, with nonzero right coordinate. -/
theorem linearHomConeSquare_signed_test (k : Type u) [Field k] [CharZero k] :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of k k)
    let T := mappingCone (𝟙 W)
    let a := mappingCone.inl (𝟙 W)
    let b := Cochain.ofHom (mappingCone.inr (𝟙 W))
    let z := δ (-2) (-1) (mappingCone.liftCochain (𝟙 T) a (0 : Cochain W T (-2)) rfl)
    let h : 𝟙 T ≫ 𝟙 T = (-𝟙 T) ≫ (-𝟙 T) := by simp
    let ψ := postcompose (R := k) (F := W) (-𝟙 T)
    let y := ((linearHomTargetConeIso k W (𝟙 T)).hom.f (-1)).hom z
    let y' := ((mappingCone.map (postcompose (𝟙 T)) ψ (postcompose (-𝟙 T)) (postcompose (𝟙 T))
      (postcompose_square k W (𝟙 T) (-𝟙 T) (-𝟙 T) (𝟙 T) h)).f (-1)).hom y
    let out := (((mappingCone.fst ψ).1.v (-1) 0 rfl).hom y',
      ((mappingCone.snd ψ).v (-1) (-1) (add_zero _)).hom y')
    out = (b, a) ∧ out ≠ linearHomConeCoords k W (𝟙 T) (-1) z ∧ a ≠ 0 := by
  intro W T a b z h ψ y y' out
  obtain ⟨hs, hn⟩ := linearHomCone_signed_test k
  change linearHomConeCoords k W (𝟙 T) (-1) z = (-b, a) at hs
  change linearHomConeCoords k W (𝟙 T) (-1) z ≠ (b, a) at hn
  have he : out = (b, a) := by
    have e := linearHomTargetConeIso_map_apply k W (𝟙 T) (-𝟙 T) (-𝟙 T) (𝟙 T) h (-1) z
    rw [hs] at e
    simpa only [Cochain.ofHom_neg, Cochain.comp_neg, Cochain.comp_id, neg_neg] using e
  refine ⟨he, fun e => hn (e.symm.trans he), fun ha => ?_⟩
  have hb : δ (-1) 0 a = b := by
    dsimp only [a, b]
    rw [mappingCone.δ_inl, Category.id_comp]
  rw [ha, δ_zero] at hb
  exact hn (hs.trans (Prod.ext (by rw [← hb, neg_zero]) rfl))

end GLCFoundations
