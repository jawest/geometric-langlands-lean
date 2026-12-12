import GLCDgMappingCone

/-!
# Mapping out of an ambient cone

Restrict a cochain of degree `n = m + 1` along the two inclusions of
`Cone(φ)` to obtain `a : Hom(F,K)^m` and `b : Hom(G,K)^n`.
The comparison sends it to `(b, (-1)^m a)` in `Cone(φ*)^m`, where
`φ*` is precomposition. The sign makes this a chain isomorphism
to the cone shifted by −1, before passing to cohomology.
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

/-- Restriction in the order of the cone of precomposition, with the sign
on the restriction to the shifted summand. -/
noncomputable def linearHomSourceConeCoords (m : ℤ) :
    Cochain (mappingCone φ) K (m + 1) ≃ₗ[R] Cochain G K (m + 1) × Cochain F K m where
  toFun z := ((Cochain.ofHom (mappingCone.inr φ)).comp z (zero_add _),
    m.negOnePow • (mappingCone.inl φ).comp z (by omega))
  invFun ba := mappingCone.descCochain φ (m.negOnePow • ba.2) ba.1 rfl
  left_inv z := by
    apply (mappingCone.ext_cochain_from_iff φ m (m + 1) rfl).mpr
    simp only [mappingCone.inl_descCochain, mappingCone.inr_descCochain,
      smul_smul, Int.units_mul_self, one_smul, and_self]
  right_inv ba := by
    simp only [mappingCone.inl_descCochain, mappingCone.inr_descCochain,
      smul_smul, Int.units_mul_self, one_smul, Prod.mk.eta]
  map_add' z w := by
    simp only [Cochain.comp_add, smul_add, Prod.mk_add_mk]
  map_smul' c z := by
    simp only [Cochain.comp_smul, smul_comm m.negOnePow c, Prod.smul_mk, RingHom.id_apply]

/-- In signed coordinates the differential is the negative of the cone
differential on the mapping complexes. -/
theorem linearHomSourceCone_differential (m : ℤ) (a : Cochain F K m) (b : Cochain G K (m + 1)) :
    δ (m + 1) (m + 1 + 1) (mappingCone.descCochain φ (m.negOnePow • a) b rfl) =
      mappingCone.descCochain φ ((m + 1).negOnePow •
        (-((Cochain.ofHom φ).comp b (zero_add _) + δ m (m + 1) a)))
        (δ (m + 1) (m + 1 + 1) b) rfl := by
  rw [mappingCone.δ_descCochain φ _ _ rfl _ rfl]
  unfold mappingCone.descCochain
  rw [δ_units_smul, Int.negOnePow_succ, Int.negOnePow_succ, neg_neg,
    Units.neg_smul, smul_neg, neg_neg, smul_add, add_comm (m.negOnePow • δ _ _ a)]

local notation "P" => precompose (R := R) (G := K) φ

private noncomputable def sourceConeEquiv (m n : ℤ) (h : m + 1 = n) :
    (mappingCone P).X m ≃ₗ[R] Cochain (mappingCone φ) K n := by
  subst n
  exact (moduleConeCoords R P m).trans (linearHomSourceConeCoords R K φ m).symm

private theorem sourceConeEquiv_comm (m n m' n' : ℤ)
    (h : m + 1 = n) (hm : m + 1 = m') (hn : n + 1 = n') (h' : m' + 1 = n')
    (z : (mappingCone P).X m) :
    δ n n' (sourceConeEquiv R K φ m n h z) =
      sourceConeEquiv R K φ m' n' h' ((-1 : ℤ).negOnePow • ((mappingCone P).d m m').hom z) := by
  subst n n' m'
  simp only [sourceConeEquiv, LinearEquiv.trans_apply, Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul, map_neg, moduleConeCoords_d]
  rw [← map_neg, Prod.neg_mk, neg_neg]
  exact linearHomSourceCone_differential K φ m _ _

/-- Mapping out of a cone gives the cone of precomposition shifted by −1. -/
noncomputable def linearHomSourceConeIso :
    linearHomComplex R (mappingCone φ) K ≅ (mappingCone P)⟦(-1 : ℤ)⟧ :=
  (HomologicalComplex.Hom.isoOfComponents
    (C₁ := (mappingCone P)⟦(-1 : ℤ)⟧) (C₂ := linearHomComplex R (mappingCone φ) K)
    (fun n => (sourceConeEquiv R K φ (n + -1) n (by omega)).toModuleIso) (by
      rintro n _ rfl
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact sourceConeEquiv_comm R K φ (n + -1) n (n + 1 + -1) (n + 1)
        (by omega) (by omega) rfl (by omega))).symm

private theorem sourceConeEquiv_apply (m n : ℤ) (h : m + 1 = n)
    (z : Cochain (mappingCone φ) K n) :
    let y := (sourceConeEquiv R K φ m n h).symm z
    (((mappingCone.fst P).1.v m n h).hom y,
      ((mappingCone.snd P).v m m (add_zero _)).hom y) =
      ((Cochain.ofHom (mappingCone.inr φ)).comp z (zero_add _),
        m.negOnePow • (mappingCone.inl φ).comp z (by omega)) := by
  subst n
  exact (moduleConeCoords R P m).apply_symm_apply (linearHomSourceConeCoords R K φ m z)

/-- The two graded projections of the actual shifted comparison, in degree `n`. -/
theorem linearHomSourceConeIso_apply (n : ℤ) (z : Cochain (mappingCone φ) K n) :
    let m := n + -1
    let y := ((linearHomSourceConeIso R K φ).hom.f n).hom z
    (((mappingCone.fst P).1.v m n (by dsimp [m]; omega)).hom y,
      ((mappingCone.snd P).v m m (add_zero _)).hom y) =
      ((Cochain.ofHom (mappingCone.inr φ)).comp z (zero_add _),
        m.negOnePow • (mappingCone.inl φ).comp z (by dsimp [m]; omega)) :=
  sourceConeEquiv_apply R K φ _ n (by omega) z

section Source

variable [Limits.HasBinaryBiproducts A] {F' G' : CochainComplex A ℤ}
variable (φ₁ : F ⟶ G) (φ₂ : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
  (h : φ₁ ≫ b = a ≫ φ₂)

local notation "Cmap" => mappingCone.map φ₁ φ₂ a b h

/-- A square acts backwards on the two restrictions, by its right and left sides. -/
theorem linearHomSourceConeCoords_map (m : ℤ) (z : Cochain (mappingCone φ₂) K (m + 1)) :
    linearHomSourceConeCoords R K φ₁ m ((Cochain.ofHom Cmap).comp z (zero_add _)) =
      ((Cochain.ofHom b).comp (linearHomSourceConeCoords R K φ₂ m z).1 (zero_add _),
       (Cochain.ofHom a).comp (linearHomSourceConeCoords R K φ₂ m z).2 (zero_add _)) := by
  apply Prod.ext
  · change (Cochain.ofHom (mappingCone.inr φ₁)).comp
      ((Cochain.ofHom Cmap).comp z (zero_add _)) (zero_add _) =
      (Cochain.ofHom b).comp ((Cochain.ofHom (mappingCone.inr φ₂)).comp z (zero_add _))
        (zero_add _)
    rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
      mappingCone.map, mappingCone.inr_desc, Cochain.ofHom_comp,
      Cochain.comp_assoc_of_first_is_zero_cochain]
  · change m.negOnePow • (mappingCone.inl φ₁).comp
      ((Cochain.ofHom Cmap).comp z (zero_add _)) (show -1 + (m + 1) = m by omega) =
      (Cochain.ofHom a).comp (m.negOnePow • (mappingCone.inl φ₂).comp z
        (show -1 + (m + 1) = m by omega)) (zero_add _)
    rw [← Cochain.comp_assoc_of_second_is_zero_cochain, mappingCone.map, mappingCone.inl_desc,
      Cochain.comp_assoc_of_first_is_zero_cochain, Cochain.comp_units_smul]

omit [Limits.HasBinaryBiproducts A] in
include h in
/-- Precomposition reverses the square. -/
theorem precompose_square :
    precompose (R := R) (G := K) φ₂ ≫ precompose a =
      precompose b ≫ precompose φ₁ := by
  rw [← precompose_comp, ← h, precompose_comp]

local notation "Dmap" => mappingCone.map (precompose φ₂) (precompose φ₁)
  (precompose b) (precompose a) (precompose_square R K φ₁ φ₂ a b h)

private theorem sourceConeEquiv_naturality (m n : ℤ) (e : m + 1 = n)
    (z : Cochain (mappingCone φ₂) K n) :
    (sourceConeEquiv R K φ₁ m n e).symm ((Cochain.ofHom Cmap).comp z (zero_add _)) =
      ((Dmap).f m).hom ((sourceConeEquiv R K φ₂ m n e).symm z) := by
  subst n
  apply (moduleConeCoords R (precompose (G := K) φ₁) m).injective
  have hm (y : (mappingCone (precompose (R := R) (G := K) φ₂)).X m) :
      moduleConeCoords R (precompose (G := K) φ₁) m (((Dmap).f m).hom y) =
        (((precompose (R := R) (G := K) b).f (m + 1)).hom
          (moduleConeCoords R (precompose (G := K) φ₂) m y).1,
         ((precompose (R := R) (G := K) a).f m).hom
          (moduleConeCoords R (precompose (G := K) φ₂) m y).2) := by
    apply Prod.ext
    · exact congrArg (fun f => f.hom y) (coneMap_fst _ _ _ _ (precompose_square R K φ₁ φ₂ a b h) m)
    · exact congrArg (fun f => f.hom y) (coneMap_snd _ _ _ _ (precompose_square R K φ₁ φ₂ a b h) m)
  rw [hm]
  simp only [sourceConeEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  exact linearHomSourceConeCoords_map R K φ₁ φ₂ a b h m z

/-- Contravariant naturality for strictly commuting squares of source arrows. -/
theorem linearHomSourceConeIso_naturality_source :
    precompose (R := R) Cmap ≫ (linearHomSourceConeIso R K φ₁).hom =
      (linearHomSourceConeIso R K φ₂).hom ≫
        (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map Dmap := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact sourceConeEquiv_naturality R K φ₁ φ₂ a b h (n + -1) n (by omega)

end Source

/-- On a constant graded line with zero differential, the differential of a
degree −3 cochain on the identity cone restricts to `b` on the left. The
second projection after comparison in degree −2 is exactly `-b`, distinct
from `b` in characteristic zero. -/
theorem linearHomSourceCone_signed_test (k : Type u) [Field k] [CharZero k] :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of k k)
    let b : Cochain W W (-3) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of k k))
    let z := mappingCone.descCochain (𝟙 W) (0 : Cochain W W (-4)) b rfl
    let dz := δ (-3) (-2) z
    let ψ := precompose (R := k) (G := W) (𝟙 W)
    let y := ((linearHomSourceConeIso k W (𝟙 W)).hom.f (-2)).hom dz
    let out := ((mappingCone.snd ψ).v (-3) (-3) (add_zero _)).hom y
    (mappingCone.inl (𝟙 W)).comp dz rfl = b ∧ out = -b ∧ out ≠ b := by
  intro W b z dz ψ y out
  have h : (mappingCone.inl (𝟙 W)).comp dz rfl = b := by
    have e : dz = mappingCone.descCochain (𝟙 W)
        (δ (-4) (-3) (0 : Cochain W W (-4)) +
          (-2 : ℤ).negOnePow • (Cochain.ofHom (𝟙 W)).comp b (zero_add _))
        (δ (-3) (-2) b) rfl :=
      mappingCone.δ_descCochain (𝟙 W) _ b rfl (-2) rfl
    rw [e, mappingCone.inl_descCochain, δ_zero, zero_add, Cochain.id_comp,
      Int.negOnePow_even (-2) ⟨-1, rfl⟩, one_smul]
  have he : out = -b := by
    have e := congrArg Prod.snd (linearHomSourceConeIso_apply k W (𝟙 W) (-2) dz)
    change out = (-3 : ℤ).negOnePow • (mappingCone.inl (𝟙 W)).comp dz rfl at e
    rwa [h, Int.negOnePow_odd (-3) ⟨-2, rfl⟩, Units.neg_smul, one_smul] at e
  refine ⟨h, he, fun eq => ?_⟩
  have h0 := Cochain.congr_v (he.symm.trans eq) 0 (-3) rfl
  rw [Cochain.neg_v] at h0
  have bad : -(1 : k) = 1 := congrArg (fun f => f.hom (1 : k)) h0
  exact one_ne_zero (CharZero.neg_eq_self_iff.mp bad)

end GLCFoundations
