import GLCAlexanderWhitneyGamma
import GLCMappingChainsComp
import GLCMappingHZero

/-!
# Simplicial composition of mapping modules

Apply the inverse Dold–Kan tensorator to the two mapping modules, then
apply Γ to composition on the good truncations. The normalized cochain
of the result is the sum of the front/back products in every dimension.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open CochainComplex.HomComplex
open scoped TensorProduct
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations

open AlexanderWhitney TruncatedHom

private theorem gamma_comp_normalized {k : Type u} [Field k]
    {K L M : ChainComplex (ModuleCat.{u} k) ℕ} (h : totalTensor K L ⟶ M) :
    (normalizedMooreComplex _).map (gammaTensorator K L ≫ Abelian.DoldKan.Γ.map h) ≫
        (normalizationAdjunction k).counit.app M =
      chainMap (Abelian.DoldKan.Γ.obj K) (Abelian.DoldKan.Γ.obj L) ≫
        totalTensorMap ((normalizationAdjunction k).counit.app K)
          ((normalizationAdjunction k).counit.app L) ≫ h := by
  have he : (normalizedMooreComplex _).map (Abelian.DoldKan.Γ.map h) ≫
      (normalizationAdjunction k).counit.app M =
      (normalizationAdjunction k).counit.app (totalTensor K L) ≫ h :=
    (normalizationAdjunction k).counit.naturality h
  rw [Functor.map_comp, Category.assoc, he, ← Category.assoc, gammaTensorator_normalized,
    Category.assoc]

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (E F G : CochainComplex A ℤ)

/-- Simplicial composition, with the later arrow in the first factor. -/
def simplicialComp :
    pointwise (mappingModule k F G) (mappingModule k E F) ⟶ mappingModule k E G :=
  mappingTensorator k (op F, G) (op E, F) ≫ Abelian.DoldKan.Γ.map (mappingChainsComp k E F G)

theorem simplicialComp_normalized :
    (normalizedMooreComplex _).map (simplicialComp k E F G) ≫ (mappingChainIso k E G).hom =
      chainMap (mappingModule k F G) (mappingModule k E F) ≫
        totalTensorMap (mappingChainIso k F G).hom (mappingChainIso k E F).hom ≫
          mappingChainsComp k E F G :=
  gamma_comp_normalized (mappingChainsComp k E F G)

/-- The top normalized cochain of a simplex. -/
def simplexRead (n : ℕ) : (mappingModule k E F) _⦋n⦌ ⟶ (linearHomComplex k E F).X (-(n : ℤ)) :=
  project (mappingModule k E F) n ≫ (mappingChainIso k E F).hom.f n ≫
    read (linearHomComplex k E F) n

/-- Evaluate the actual composition morphism on two simplices. -/
def composeSimplex {n : ℕ} (g : (mappingModule k F G) _⦋n⦌) (f : (mappingModule k E F) _⦋n⦌) :
    (mappingModule k E G) _⦋n⦌ :=
  ((simplicialComp k E F G).app (op ⦋n⦌)).hom (g ⊗ₜ[k] f)

theorem composeSimplex_read {n : ℕ}
    (g : (mappingModule k F G) _⦋n⦌) (f : (mappingModule k E F) _⦋n⦌) :
    (simplexRead k E G n).hom (composeSimplex k E F G g f) =
      sumCuts n (fun p q h =>
        Cochain.comp ((simplexRead k E F q).hom (((mappingModule k E F).map (back h).op).hom f))
          ((simplexRead k F G p).hom (((mappingModule k F G).map (front h).op).hom g))
          (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega)) := by
  let X := mappingModule k F G
  let Y := mappingModule k E F
  have he := HomologicalComplex.congr_hom (simplicialComp_normalized k E F G) n
  simp only [HomologicalComplex.comp_f] at he
  rw [simplexRead, ModuleCat.hom_comp, LinearMap.comp_apply, composeSimplex,
    ← map_normalizedPair X (simplicialComp k E F G) g f]
  change ((_ ≫ _ ≫ read (linearHomComplex k E G) n)).hom (normalizedPair X Y g f) = _
  rw [← Category.assoc, he, Category.assoc]
  simp only [chainMap, degreeMap, sumCuts, Preadditive.sum_comp, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, normalizedCut_pair,
    ← Category.assoc, summand_naturality, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact mappingChainsComp_tmul k E F G _ _ _

theorem simplexRead_vertex (x : (mappingModule k E F) _⦋0⦌) :
    (simplexRead k E F 0).hom x = Cochain.ofHom (vertexHomEquiv k E F x) := by
  let X := mappingModule k E F
  have hp : project X 0 = (Moore.vertexIso X).inv := by
    rw [← cancel_epi (Moore.vertexIso X).hom, Iso.hom_inv_id]
    exact includeN_project X 0
  let K := linearHomComplex k E F
  let w := (Moore.vertexIso X).inv ≫ (mappingChainIso k E F).hom.f 0 ≫ read K 0
  let z : (cochainDgModel k).CyclesZero E F :=
    ⟨w.hom x, by
      have h : w ≫ K.d 0 1 = 0 := by
        unfold w
        rw [Category.assoc, Category.assoc, read_closed,
          Limits.comp_zero, Limits.comp_zero]
      exact congrArg (fun f => ModuleCat.Hom.hom f x) h⟩
  rw [simplexRead, hp]
  exact (ofHom_cochainHomOfCycle k z).symm

private theorem front_full (n : ℕ) : front (add_zero n) = 𝟙 _ := by
  ext i
  simp [front, SimplexCategory.subinterval]

private theorem back_full (n : ℕ) : back (zero_add n) = 𝟙 _ := by
  ext i
  simp [back, SimplexCategory.subinterval]

/-- The composite vertex represents the ordinary composite of chain maps. -/
theorem composeSimplex_vertex (g : (mappingModule k F G) _⦋0⦌) (f : (mappingModule k E F) _⦋0⦌) :
    vertexHomEquiv k E G (composeSimplex k E F G g f) =
      vertexHomEquiv k E F f ≫ vertexHomEquiv k F G g := by
  apply Cochain.ofHom_injective
  rw [← simplexRead_vertex, composeSimplex_read, sumCuts_zero, back_full, front_full,
    op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, ModuleCat.hom_id,
    LinearMap.id_apply, LinearMap.id_apply, simplexRead_vertex, simplexRead_vertex, Cochain.ofHom_comp]

theorem simplexRead_degenerate {n : ℕ} (i : Fin (n + 1)) (x : (mappingModule k E F) _⦋n⦌) :
    (simplexRead k E F (n+1)).hom (((mappingModule k E F).σ i).hom x) = 0 := by
  have hi : ¬ Mono (SimplexCategory.σ i) := by
    rw [SimplexCategory.mono_iff_injective]
    intro hinj
    apply (Fin.ne_of_lt (Fin.castSucc_lt_succ i))
    apply hinj
    change i.predAbove i.castSucc = i.predAbove i.succ
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have h : (mappingModule k E F).σ i ≫ simplexRead k E F (n+1) = 0 := by
    rw [simplexRead, ← Category.assoc]
    erw [project_degenerate _ _ hi, Limits.zero_comp]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

/-- Opposite degeneracies of two edges leave exactly the middle cut. -/
theorem composeSimplex_mixed (g : (mappingModule k F G) _⦋1⦌) (f : (mappingModule k E F) _⦋1⦌) :
    (simplexRead k E G 2).hom (composeSimplex k E F G
      (((mappingModule k F G).σ 1).hom g) (((mappingModule k E F).σ 0).hom f)) =
    Cochain.comp ((simplexRead k E F 1).hom f) ((simplexRead k F G 1).hom g) (by decide) := by
  have hg : (mappingModule k F G).σ (1 : Fin 2) ≫
      (mappingModule k F G).map (SimplexCategory.δ 2).op = 𝟙 _ :=
    (mappingModule k F G).δ_comp_σ_succ (i := (1 : Fin 2))
  have hf : (mappingModule k E F).σ (0 : Fin 2) ≫
      (mappingModule k E F).map (SimplexCategory.δ 0).op = 𝟙 _ :=
    (mappingModule k E F).δ_comp_σ_self (i := (0 : Fin 2))
  rw [composeSimplex_read, sumCuts_left, sumCuts_left, sumCuts_zero, back_full,
    front_full, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, ModuleCat.hom_id, LinearMap.id_apply, LinearMap.id_apply,
    simplexRead_degenerate, simplexRead_degenerate, Cochain.zero_comp, Cochain.comp_zero,
    add_zero, zero_add, triangle_cut.1, triangle_cut.2]
  exact congrArg₂ (fun a b => Cochain.comp ((simplexRead k E F 1).hom a)
    ((simplexRead k F G 1).hom b) (by decide))
    (congrArg (fun m => ModuleCat.Hom.hom m f) hf)
    (congrArg (fun m => ModuleCat.Hom.hom m g) hg)

/-- An actual edge realizing a prescribed degree −1 cochain. -/
def cochainEdge (f : Cochain E F (-1)) : (mappingModule k E F) _⦋1⦌ :=
  (includeN (mappingModule k E F) 1).hom
    (gammaEdge (mappingChainObj k E F) (mappingOne k E F f))

theorem simplexRead_cochainEdge (f : Cochain E F (-1)) :
    (simplexRead k E F 1).hom (cochainEdge k E F f) = f := by
  unfold cochainEdge
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, simplexRead, ← Category.assoc,
    includeN_project, Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [gammaEdge_counit, read_mappingOne]

/-- The totally degenerate simplex of the identity chain map. -/
def identitySimplex (n : ℕ) : (mappingModule k E E) _⦋n⦌ :=
  ((mappingModule k E E).map (⦋n⦌.const ⦋0⦌ 0).op).hom
    ((vertexHomEquiv k E E).symm (𝟙 E))

theorem identitySimplex_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    ((mappingModule k E E).map θ.op).hom (identitySimplex k E n) =
      identitySimplex k E m := by
  have h : (⦋n⦌.const ⦋0⦌ 0).op ≫ θ.op = (⦋m⦌.const ⦋0⦌ 0).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  unfold identitySimplex
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← CategoryTheory.Functor.map_comp, h]

private theorem read_identityZero :
    (simplexRead k E E 0).hom (identitySimplex k E 0) = Cochain.ofHom (𝟙 E) := by
  rw [simplexRead_vertex, identitySimplex,
    show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply]

private theorem read_identitySucc (n : ℕ) :
    (simplexRead k E E (n+1)).hom (identitySimplex k E (n+1)) = 0 := by
  rw [← identitySimplex_map k E (SimplexCategory.σ (0 : Fin (n + 1)))]
  exact simplexRead_degenerate k E E 0 _

private theorem read_leftId {n : ℕ} (x : (mappingModule k E F) _⦋n⦌) :
    (simplexRead k E F n).hom (composeSimplex k E F F (identitySimplex k F n) x) =
      (simplexRead k E F n).hom x := by
  rw [composeSimplex_read]
  simp only [identitySimplex_map]
  cases n with
  | zero => rw [sumCuts_zero, back_full, op_id, CategoryTheory.Functor.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, read_identityZero, Cochain.comp_id]
  | succ n =>
    rw [sumCuts_left, back_full, op_id, CategoryTheory.Functor.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, read_identityZero, Cochain.comp_id]
    simp only [sumCuts, read_identitySucc, Cochain.comp_zero, Finset.sum_const_zero, add_zero]

private theorem read_rightId {n : ℕ} (x : (mappingModule k E F) _⦋n⦌) :
    (simplexRead k E F n).hom (composeSimplex k E E F x (identitySimplex k E n)) =
      (simplexRead k E F n).hom x := by
  rw [composeSimplex_read]
  simp only [identitySimplex_map]
  cases n with
  | zero => rw [sumCuts_zero, front_full, op_id, CategoryTheory.Functor.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, read_identityZero, Cochain.id_comp]
  | succ n =>
    rw [sumCuts_right, front_full, op_id, CategoryTheory.Functor.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, read_identityZero, Cochain.id_comp]
    simp only [sumCuts, read_identitySucc, Cochain.zero_comp, Finset.sum_const_zero, zero_add]

/-- A simplicial morphism into a mapping module is detected by reading
the top cochain on every simplex, in every dimension. -/
theorem simplexRead_ext {X : SimplicialObject (ModuleCat.{u} k)}
    {a b : X ⟶ mappingModule k E F}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌),
      (simplexRead k E F n).hom ((a.app (op ⦋n⦌)).hom x) =
        (simplexRead k E F n).hom ((b.app (op ⦋n⦌)).hom x)) : a = b := by
  apply (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).functor.map_injective
  change (normalizedMooreComplex _).map a = (normalizedMooreComplex _).map b
  rw [← cancel_mono (mappingChainIso k E F).hom]
  ext n : 1
  rw [← cancel_mono (read (linearHomComplex k E F) n)]
  have he : a.app (op ⦋n⦌) ≫ simplexRead k E F n = b.app (op ⦋n⦌) ≫ simplexRead k E F n :=
    ModuleCat.hom_ext (LinearMap.ext (h n))
  simp only [simplexRead, ← Category.assoc, project_naturality] at he
  have hp := congrArg (fun f => includeN X n ≫ f) he
  simp only [← Category.assoc, includeN_project, Category.id_comp] at hp
  exact hp

/-- The simplicial unit selects the identity chain map. -/
def simplicialId : pointwiseUnit k ⟶ mappingModule k E E where
  app a := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (identitySimplex k E a.unop.len))
  naturality a b θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • identitySimplex k E b.unop.len =
      ((mappingModule k E E).map θ).hom (r • identitySimplex k E a.unop.len)
    rw [map_smul]
    exact congrArg (fun z => (r : k) • z) (identitySimplex_map k E
      (m := b.unop.len) (n := a.unop.len) θ.unop).symm

private theorem simplicialId_one (n : ℕ) :
    ((simplicialId k E).app (op ⦋n⦌)).hom (1 : k) = identitySimplex k E n :=
  LinearMap.toSpanSingleton_one k _ _

theorem simplicialComp_leftId :
    pointwiseMap _ _ (simplicialId k F) (𝟙 (mappingModule k E F)) ≫ simplicialComp k E F F =
      (pointwiseLeft (mappingModule k E F)).hom := by
  rw [← cancel_epi (pointwiseLeft (mappingModule k E F)).inv, Iso.inv_hom_id]
  apply simplexRead_ext
  intro n x
  let u := (simplicialId k F).app (op ⦋n⦌)
  change (simplexRead k E F n).hom
    (composeSimplex k E F F (u.hom (1 : k)) x) = (simplexRead k E F n).hom x
  rw [simplicialId_one, read_leftId]

theorem simplicialComp_rightId :
    pointwiseMap _ _ (𝟙 (mappingModule k E F)) (simplicialId k E) ≫ simplicialComp k E E F =
      (pointwiseRight (mappingModule k E F)).hom := by
  rw [← cancel_epi (pointwiseRight (mappingModule k E F)).inv, Iso.inv_hom_id]
  apply simplexRead_ext
  intro n x
  let u := (simplicialId k E).app (op ⦋n⦌)
  change (simplexRead k E F n).hom
    (composeSimplex k E E F x (u.hom (1 : k))) = (simplexRead k E F n).hom x
  rw [simplicialId_one, read_rightId]

end GLCFoundations
