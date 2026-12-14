import GLCDgMappingCone
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Mapping out of an ambient cone

Restrict a cochain of degree `n = m + 1` along the two inclusions of
`Cone(φ)` to obtain `a : Hom(F,K)^m` and `b : Hom(G,K)^n`.
The comparison sends it to `(b, (-1)^m a)` in `Cone(φ*)^m`, where
`φ*` is precomposition. The sign makes this a chain isomorphism
to the cone shifted by −1, before passing to cohomology.
It is natural in `K`. With binary biproducts the comparison is natural
on the product of the opposite arrow category and the target category.
For fixed `K`, acyclicity of this Hom complex detects whether `φ*` is a
quasi-isomorphism. The abelian cone criterion is applied in modules.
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

/-- The same signed coordinates with the suspension on the source. This
places the unshifted cone of precomposition in its standard triangle. -/
noncomputable def linearHomSourceConeSuspIso :
    (linearHomComplex R (mappingCone φ) K)⟦(1 : ℤ)⟧ ≅ mappingCone P :=
  (HomologicalComplex.Hom.isoOfComponents
    (C₁ := mappingCone P) (C₂ := (linearHomComplex R (mappingCone φ) K)⟦(1 : ℤ)⟧)
    (fun m => (sourceConeEquiv R K φ m (m + 1) rfl).toModuleIso) (by
      rintro m _ rfl
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change (1 : ℤ).negOnePow • δ (m + 1) (m + 1 + 1)
          (sourceConeEquiv R K φ m (m + 1) rfl z) =
        sourceConeEquiv R K φ (m + 1) (m + 1 + 1) rfl (((mappingCone P).d m (m + 1)).hom z)
      rw [sourceConeEquiv_comm R K φ m (m + 1) (m + 1) (m + 1 + 1) rfl rfl rfl rfl,
        Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, neg_neg])).symm

/-- Mathlib's third triangle map uses minus the first projection.
In signed coordinates this becomes minus restriction along the cone inclusion. -/
theorem linearHomSourceConeSuspIso_triangle :
    (linearHomSourceConeSuspIso R K φ).hom ≫ (mappingCone.triangle P).mor₃ =
      -(precompose (R := R) (G := K) (mappingCone.inr φ))⟦(1 : ℤ)⟧' := by
  ext1 n
  have hf : (mappingCone.triangle P).mor₃.f n = -((mappingCone.fst P).1.v n (n + 1) rfl) := by
    apply mappingCone.ext_from P (n + 1) n rfl <;> simp [CochainComplex.shiftFunctorObjXIso]
  rw [HomologicalComplex.comp_f, HomologicalComplex.neg_f_apply, hf, Preadditive.comp_neg]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact congrArg Prod.fst (sourceConeEquiv_apply R K φ n (n + 1) rfl z)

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

section Target

variable {L : CochainComplex A ℤ} (g : K ⟶ L)

/-- Postcomposition acts on both restrictions, preserving the sign in degree `m`. -/
theorem linearHomSourceConeCoords_postcompose (m : ℤ)
    (z : Cochain (mappingCone φ) K (m + 1)) :
    linearHomSourceConeCoords R L φ m (z.comp (Cochain.ofHom g) (add_zero _)) =
      ((linearHomSourceConeCoords R K φ m z).1.comp (Cochain.ofHom g) (add_zero _),
       (linearHomSourceConeCoords R K φ m z).2.comp (Cochain.ofHom g) (add_zero _)) := by
  apply Prod.ext
  · exact (Cochain.comp_assoc_of_third_is_zero_cochain (Cochain.ofHom (mappingCone.inr φ))
      z (Cochain.ofHom g) (zero_add _)).symm
  · change m.negOnePow • (mappingCone.inl φ).comp (z.comp (Cochain.ofHom g) (add_zero _))
        (show -1 + (m + 1) = m by omega) =
      (m.negOnePow • (mappingCone.inl φ).comp z (show -1 + (m + 1) = m by omega)).comp
        (Cochain.ofHom g) (add_zero _)
    rw [Cochain.units_smul_comp, Cochain.comp_assoc_of_third_is_zero_cochain]

local notation "Q" => precompose (R := R) (G := L) φ
local notation "Tmap" => mappingCone.map P Q (postcompose g) (postcompose g)
  (precompose_postcompose φ g)

private theorem sourceConeEquiv_postcompose (m n : ℤ) (e : m + 1 = n)
    (z : Cochain (mappingCone φ) K n) :
    (sourceConeEquiv R L φ m n e).symm (z.comp (Cochain.ofHom g) (add_zero _)) =
      ((Tmap).f m).hom ((sourceConeEquiv R K φ m n e).symm z) := by
  subst n
  apply (moduleConeCoords R Q m).injective
  have hm (y : (mappingCone P).X m) :
      moduleConeCoords R Q m (((Tmap).f m).hom y) =
        (((postcompose (R := R) (F := G) g).f (m + 1)).hom (moduleConeCoords R P m y).1,
         ((postcompose (R := R) (F := F) g).f m).hom (moduleConeCoords R P m y).2) := by
    apply Prod.ext
    · exact congrArg (fun f => f.hom y) (coneMap_fst P Q _ _ (precompose_postcompose φ g) m)
    · exact congrArg (fun f => f.hom y) (coneMap_snd P Q _ _ (precompose_postcompose φ g) m)
  rw [hm]
  simp only [sourceConeEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  exact linearHomSourceConeCoords_postcompose R K φ g m z

/-- The comparison intertwines postcomposition and the shifted map of cones. -/
theorem linearHomSourceConeIso_naturality_target :
    postcompose (R := R) g ≫ (linearHomSourceConeIso R L φ).hom =
      (linearHomSourceConeIso R K φ).hom ≫
        (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map Tmap := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact sourceConeEquiv_postcompose R K φ g (n + -1) n (by omega)

end Target

/-- For fixed `φ`, varying the target gives an arrow of mapping complexes
at each object and a square of postcomposition maps at each morphism. -/
def precomposeArrow :
    CochainComplex A ℤ ⥤ Arrow (CochainComplex (ModuleCat.{v} R) ℤ) where
  obj K := Arrow.mk (precompose (R := R) (G := K) φ)
  map g := Arrow.homMk' (postcompose g) (postcompose g) (precompose_postcompose φ g).symm
  map_id _ := Arrow.hom_ext _ _ postcompose_id postcompose_id
  map_comp g g' := Arrow.hom_ext _ _ (postcompose_comp g g') (postcompose_comp g g')

/-- The signed comparison as a natural isomorphism in the target complex. -/
noncomputable def linearHomSourceConeNatIso :
    mappingInTarget R (mappingCone φ) ≅
      precomposeArrow R φ ⋙ cochainConeFunctor (ModuleCat.{v} R) ⋙
        CategoryTheory.shiftFunctor _ (-1 : ℤ) :=
  NatIso.ofComponents (fun K => linearHomSourceConeIso R K φ)
    (fun g => linearHomSourceConeIso_naturality_target R _ φ g)

/-- Postcompose by `-𝟙` on a graded line. In degree −2 the induced map
of shifted cones sends `(b, -a)` to `(-b, a)`, changing both projections. -/
theorem linearHomSourceConeTarget_signed_test (k : Type u) [Field k] [CharZero k] :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of k k)
    let a : Cochain W W (-3) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of k k))
    let b : Cochain W W (-2) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of k k))
    let z := mappingCone.descCochain (𝟙 W) a b rfl
    let ψ := precompose (R := k) (G := W) (𝟙 W)
    let y := ((linearHomSourceConeIso k W (𝟙 W)).hom.f (-2)).hom z
    let t := mappingCone.map ψ ψ (postcompose (-𝟙 W)) (postcompose (-𝟙 W))
      (precompose_postcompose (𝟙 W) (-𝟙 W))
    let y' := ((t⟦(-1 : ℤ)⟧').f (-2)).hom y
    let coords := fun x : (mappingCone ψ).X (-3) => moduleConeCoords k ψ (-3) x
    coords y = (b, -a) ∧ coords y' = (-b, a) ∧
      (coords y').1 ≠ (coords y).1 ∧ (coords y').2 ≠ (coords y).2 := by
  intro W a b z ψ y t y' coords
  have h : coords y = (b, -a) := by
    have e := linearHomSourceConeIso_apply k W (𝟙 W) (-2) z
    change coords y = ((Cochain.ofHom (mappingCone.inr (𝟙 W))).comp z (zero_add _),
      (-3 : ℤ).negOnePow • (mappingCone.inl (𝟙 W)).comp z rfl) at e
    simpa only [z, mappingCone.inl_descCochain, mappingCone.inr_descCochain,
      Int.negOnePow_odd (-3) ⟨-2, rfl⟩, Units.neg_smul, one_smul] using e
  have h' : coords y' = (-b, a) := by
    have e := congrArg (fun f => (f.f (-2)).hom z)
      (linearHomSourceConeIso_naturality_target k W (𝟙 W) (-𝟙 W))
    change ((linearHomSourceConeIso k W (𝟙 W)).hom.f (-2)).hom
      (z.comp (Cochain.ofHom (-𝟙 W)) (add_zero _)) = y' at e
    rw [Cochain.ofHom_neg, Cochain.comp_neg, Cochain.comp_id, map_neg] at e
    change -y = y' at e
    rw [← e, show coords (-y) = -coords y from map_neg (moduleConeCoords k ψ (-3)) y,
      h, Prod.neg_mk, neg_neg]
  rw [h, h']
  refine ⟨rfl, rfl, fun he => ?_, fun he => ?_⟩
  · have h0 := Cochain.congr_v (show -b = b from he) 0 (-2) rfl
    rw [Cochain.neg_v] at h0
    have bad : -(1 : k) = 1 := congrArg (fun f => f.hom (1 : k)) h0
    exact one_ne_zero (CharZero.neg_eq_self_iff.mp bad)
  · have h0 := Cochain.congr_v (show -a = a from he.symm) 0 (-3) rfl
    rw [Cochain.neg_v] at h0
    have bad : -(1 : k) = 1 := congrArg (fun f => f.hom (1 : k)) h0
    exact one_ne_zero (CharZero.neg_eq_self_iff.mp bad)

section Mixed

variable {F' G' L : CochainComplex A ℤ}
variable (φ₁ : F ⟶ G) (φ₂ : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
  (h : φ₁ ≫ b = a ≫ φ₂) (g : K ⟶ L)

include h in
/-- Vary the source arrow and the target simultaneously. The two sides of
the induced square precompose by `b` and `a`, then postcompose by `g`. -/
theorem precompose_mixed_square :
    precompose (R := R) (G := K) φ₂ ≫ (precompose a ≫ postcompose g) =
      (precompose b ≫ postcompose g) ≫ precompose φ₁ := by
  rw [← Category.assoc, precompose_square R K φ₁ φ₂ a b h, Category.assoc,
    precompose_postcompose φ₁ g, Category.assoc]

private def mappingFromArrowEnd
    (side : Arrow (CochainComplex A ℤ) ⥤ CochainComplex A ℤ) :=
  side.op.prod (𝟭 (CochainComplex A ℤ)) ⋙ uncurry.obj (mappingBifunctor R)

/-- The precomposition arrow is functorial on pairs of an opposite
source arrow and a target complex. -/
def precomposeArrowProd :
    (Arrow (CochainComplex A ℤ))ᵒᵖ × CochainComplex A ℤ ⥤
      Arrow (CochainComplex (ModuleCat.{v} R) ℤ) where
  obj X := Arrow.mk (precompose (R := R) (G := X.2) X.1.unop.hom)
  map s := Arrow.homMk' (precompose s.1.unop.right ≫ postcompose s.2)
    (precompose s.1.unop.left ≫ postcompose s.2)
    (precompose_mixed_square R _ _ _ _ _ (Arrow.w s.1.unop).symm s.2).symm
  map_id X := Arrow.hom_ext _ _
    ((mappingFromArrowEnd R Arrow.rightFunc).map_id X)
    ((mappingFromArrowEnd R Arrow.leftFunc).map_id X)
  map_comp s t := Arrow.hom_ext _ _
    ((mappingFromArrowEnd R Arrow.rightFunc).map_comp s t)
    ((mappingFromArrowEnd R Arrow.leftFunc).map_comp s t)

variable [Limits.HasBinaryBiproducts A]

/-- Mixed naturality as a single shifted map of cones of precomposition. -/
theorem linearHomSourceConeIso_naturality_mixed :
    (precompose (R := R) (mappingCone.map φ₁ φ₂ a b h) ≫ postcompose g) ≫
        (linearHomSourceConeIso R L φ₁).hom =
      (linearHomSourceConeIso R K φ₂).hom ≫
        (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map
          (mappingCone.map (precompose φ₂) (precompose φ₁)
            (precompose b ≫ postcompose g) (precompose a ≫ postcompose g)
            (precompose_mixed_square R K φ₁ φ₂ a b h g)) := by
  rw [Category.assoc, linearHomSourceConeIso_naturality_target, ← Category.assoc,
    linearHomSourceConeIso_naturality_source, Category.assoc, ← Functor.map_comp,
    ← mappingCone.map_comp]

/-- The signed cone comparison, natural in both the source arrow
(contravariantly) and the target complex (covariantly). -/
noncomputable def linearHomSourceConeProdNatIso :
    (cochainConeFunctor A).op.prod (𝟭 (CochainComplex A ℤ)) ⋙
        uncurry.obj (mappingBifunctor R) ≅
      precomposeArrowProd (A := A) R ⋙ cochainConeFunctor (ModuleCat.{v} R) ⋙
        CategoryTheory.shiftFunctor _ (-1 : ℤ) :=
  NatIso.ofComponents (fun X => linearHomSourceConeIso R X.2 X.1.unop.hom) (by
    intro X Y s
    exact linearHomSourceConeIso_naturality_mixed R X.2 Y.1.unop.hom X.1.unop.hom
      s.1.unop.left s.1.unop.right (Arrow.w s.1.unop).symm s.2)

/-- The source square from `-𝟙` to `𝟙` with sides `(-𝟙, 𝟙)`, together
with target map `-𝟙`, takes the signed coordinates `(b, -a)` to `(-b, -a)`
in degree −2. The two negations on the left restriction cancel. -/
theorem linearHomSourceConeMixed_signed_test (W : CochainComplex A ℤ)
    (α : Cochain W K (-3)) (β : Cochain W K (-2)) :
    let z := mappingCone.descCochain (𝟙 W) α β rfl
    let h : (-𝟙 W) ≫ 𝟙 W = (-𝟙 W) ≫ 𝟙 W := rfl
    let ψ := precompose (R := R) (G := K) (𝟙 W)
    let ψ' := precompose (R := R) (G := K) (-𝟙 W)
    let y := ((linearHomSourceConeIso R K (𝟙 W)).hom.f (-2)).hom z
    let t := mappingCone.map ψ ψ' (precompose (𝟙 W) ≫ postcompose (-𝟙 K))
      (precompose (-𝟙 W) ≫ postcompose (-𝟙 K))
      (precompose_mixed_square R K (-𝟙 W) (𝟙 W) (-𝟙 W) (𝟙 W) h (-𝟙 K))
    let y' := ((t⟦(-1 : ℤ)⟧').f (-2)).hom y
    moduleConeCoords R ψ (-3) y = (β, -α) ∧ moduleConeCoords R ψ' (-3) y' = (-β, -α) := by
  intro z h ψ ψ' y t y'
  have hz : linearHomSourceConeCoords R K (𝟙 W) (-3) z = (β, -α) := by
    change ((Cochain.ofHom (mappingCone.inr (𝟙 W))).comp z (zero_add _),
      (-3 : ℤ).negOnePow • (mappingCone.inl (𝟙 W)).comp z rfl) = (β, -α)
    simp only [z, mappingCone.inl_descCochain, mappingCone.inr_descCochain,
      Int.negOnePow_odd (-3) ⟨-2, rfl⟩, Units.neg_smul, one_smul]
  refine ⟨(linearHomSourceConeIso_apply R K (𝟙 W) (-2) z).trans hz, ?_⟩
  let s := mappingCone.map (-𝟙 W) (𝟙 W) (-𝟙 W) (𝟙 W) h
  let w := (Cochain.ofHom s).comp z (zero_add _)
  let w' := w.comp (Cochain.ofHom (-𝟙 K)) (add_zero _)
  have e := congrArg (fun f => (f.f (-2)).hom z)
    (linearHomSourceConeIso_naturality_mixed R K (-𝟙 W) (𝟙 W) (-𝟙 W) (𝟙 W) h (-𝟙 K))
  change ((linearHomSourceConeIso R K (-𝟙 W)).hom.f (-2)).hom w' = y' at e
  rw [← e]
  have hw : linearHomSourceConeCoords R K (-𝟙 W) (-3) w = (β, α) := by
    have hs := linearHomSourceConeCoords_map R K (-𝟙 W) (𝟙 W) (-𝟙 W) (𝟙 W) h (-3) (by exact z)
    rw [hz] at hs
    simpa only [Cochain.ofHom_neg, Cochain.neg_comp, Cochain.id_comp, neg_neg] using hs
  have hw' := linearHomSourceConeCoords_postcompose R K (-𝟙 W) (-𝟙 K) (-3) (by exact w)
  rw [hw] at hw'
  apply (linearHomSourceConeIso_apply R K (-𝟙 W) (-2) w').trans
  change linearHomSourceConeCoords R K (-𝟙 W) (-3) w' = (-β, -α)
  simpa only [w', Cochain.ofHom_neg, Cochain.comp_neg, Cochain.comp_id] using hw'

end Mixed

section Detection

/-- In an abelian category, membership in the quasi-isomorphisms is
detected by the third object of Mathlib's distinguished cone triangle. -/
theorem quasiIso_iff_mappingCone_acyclic {B : Type*} [Category B] [Abelian B]
    {M N : CochainComplex B ℤ} (f : M ⟶ N) :
    QuasiIso f ↔ (mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W,
    acyclic_iff, ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt]
  exact (HomotopyCategory.subcategoryAcyclic B).mem_W_iff_of_distinguished
    (mappingCone.triangleh f) (HomotopyCategory.mappingCone_triangleh_distinguished f)

/-- The signed source-cone comparison identifies degree `n` cohomology
with degree `n−1` cohomology of the cone of precomposition. -/
noncomputable def linearHomSourceConeHomologyIso (n : ℤ) :
    (linearHomComplex R (mappingCone φ) K).homology n ≅ (mappingCone P).homology (n - 1) :=
  (homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) n).mapIso
      (linearHomSourceConeIso R K φ) ≪≫
    ((homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) 0).shiftIso
      (-1 : ℤ) n (n - 1) (by omega)).app (mappingCone P)

/-- Exactness in the two mapping complexes differs by one degree. -/
theorem linearHomSourceCone_exactAt_iff (n : ℤ) :
    (linearHomComplex R (mappingCone φ) K).ExactAt n ↔ (mappingCone P).ExactAt (n - 1) := by
  rw [exactAt_iff_isZero_homology, exactAt_iff_isZero_homology]
  exact (linearHomSourceConeHomologyIso R K φ n).isZero_iff

/-- For a fixed target, precomposition is a quasi-isomorphism exactly when
the full linear complex of maps out of the source cone is acyclic. -/
theorem precompose_quasiIso_iff_linearHomSourceCone_acyclic :
    QuasiIso P ↔ (linearHomComplex R (mappingCone φ) K).Acyclic := by
  rw [quasiIso_iff_mappingCone_acyclic]
  constructor
  · exact fun h n => (linearHomSourceCone_exactAt_iff R K φ n).mpr (h _)
  · intro h m
    simpa using (linearHomSourceCone_exactAt_iff R K φ (m + 1)).mp (h _)

/-- If precomposition vanishes, a nonzero class of maps from `F` survives
one degree higher on the source cone. The right inclusion into the cone
of the zero map has a chain retraction. -/
theorem linearHomSourceCone_not_exactAt_of_precompose_zero (h : P = 0) (n : ℤ)
    (x : (linearHomComplex R F K).homology (n - 1)) (hx : x ≠ 0) :
    ¬ (linearHomComplex R (mappingCone φ) K).ExactAt n := by
  rw [linearHomSourceCone_exactAt_iff, exactAt_iff_isZero_homology]
  intro hz
  let p := mappingCone.desc P 0 (𝟙 (linearHomComplex R F K))
    (by rw [Category.comp_id, h, Cochain.ofHom_zero, δ_zero])
  have hp : mappingCone.inr P ≫ p = 𝟙 _ := mappingCone.inr_desc _ _ _ _
  have e : homologyMap (mappingCone.inr P) (n - 1) ≫ homologyMap p (n - 1) = 𝟙 _ := by
    rw [← homologyMap_comp, hp, homologyMap_id]
  rw [hz.eq_of_tgt (homologyMap (mappingCone.inr P) (n - 1)) 0, Limits.zero_comp] at e
  exact hx (congrArg (fun f => f.hom x) e.symm)

end Detection

end GLCFoundations
