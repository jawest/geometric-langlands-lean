import GLCAmitsurIntrinsicModel

/-! Inverse Dold–Kan composition for the project's dg models.
The calculation generalizes the project's cochain-specific
GLCMappingSimplicialComp to any such model. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom

theorem gamma_comp_normalized {k : Type u} [CommRing k]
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


variable {k : Type u} [CommRing k] {X : Type v} (C : DgModel.{u,u,v} k X) (E F G H : X)

abbrev space := Abelian.DoldKan.Γ.obj (obj C E F)
abbrev iso := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).counitIso.app (obj C E F)

def compose : pointwise (space C F G) (space C E F) ⟶ space C E G :=
  gammaTensorator (obj C F G) (obj C E F) ≫ Abelian.DoldKan.Γ.map (TruncatedHom.comp C E F G)

theorem normalized_comp :
    (normalizedMooreComplex _).map (compose C E F G) ≫ (iso C E G).hom =
      chainMap (space C F G) (space C E F) ≫
        totalTensorMap (iso C F G).hom (iso C E F).hom ≫
          TruncatedHom.comp C E F G :=
  gamma_comp_normalized (TruncatedHom.comp C E F G)

/-- The top normalized cochain of a simplex. -/
def topRead (n : ℕ) : (space C E F) _⦋n⦌ ⟶ (C.hom E F).X (-(n : ℤ)) :=
  project (space C E F) n ≫ (iso C E F).hom.f n ≫
    read (C.hom E F) n

/-- Evaluate the actual composition morphism on two simplices. -/
def multiply {n : ℕ} (g : (space C F G) _⦋n⦌) (f : (space C E F) _⦋n⦌) :
    (space C E G) _⦋n⦌ :=
  ((compose C E F G).app (op ⦋n⦌)).hom (g ⊗ₜ[k] f)

theorem multiply_read {n : ℕ}
    (g : (space C F G) _⦋n⦌) (f : (space C E F) _⦋n⦌) :
    (topRead C E G n).hom (multiply C E F G g f) =
      sumCuts n (fun p q h =>
        C.comp (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega)
          ((topRead C E F q).hom (((space C E F).map (back h).op).hom f))
          ((topRead C F G p).hom (((space C F G).map (front h).op).hom g))) := by
  let X := space C F G
  let Y := space C E F
  have he := HomologicalComplex.congr_hom (normalized_comp C E F G) n
  simp only [HomologicalComplex.comp_f] at he
  rw [topRead, ModuleCat.hom_comp, LinearMap.comp_apply, multiply,
    ← map_normalizedPair X (compose C E F G) g f]
  change ((_ ≫ _ ≫ read (C.hom E G) n)).hom (normalizedPair X Y g f) = _
  rw [← Category.assoc, he, Category.assoc]
  simp only [chainMap, degreeMap, sumCuts, Preadditive.sum_comp, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, normalizedCut_pair,
    ← Category.assoc, summand_naturality, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact degree_tmul C E F G _ _ _


theorem front_full (n : ℕ) : front (add_zero n) = 𝟙 _ := by
  ext i
  simp [front, SimplexCategory.subinterval]

theorem back_full (n : ℕ) : back (zero_add n) = 𝟙 _ := by
  ext i
  simp [back, SimplexCategory.subinterval]


theorem topRead_degenerate {n : ℕ} (i : Fin (n + 1)) (x : (space C E F) _⦋n⦌) :
    (topRead C E F (n+1)).hom (((space C E F).σ i).hom x) = 0 := by
  have hi : ¬ Mono (SimplexCategory.σ i) := by
    rw [SimplexCategory.mono_iff_injective]
    intro hinj
    apply (Fin.ne_of_lt (Fin.castSucc_lt_succ i))
    apply hinj
    change i.predAbove i.castSucc = i.predAbove i.succ
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have h : (space C E F).σ i ≫ topRead C E F (n+1) = 0 := by
    rw [topRead, ← Category.assoc]
    erw [project_degenerate _ _ hi, Limits.zero_comp]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h


/-- A simplicial morphism into a mapping module is detected by reading
the top cochain on every simplex, in every dimension. -/
theorem topRead_ext {Y : SimplicialObject (ModuleCat.{u} k)}
    {a b : Y ⟶ space C E F}
    (h : ∀ (n : ℕ) (x : Y _⦋n⦌),
      (topRead C E F n).hom ((a.app (op ⦋n⦌)).hom x) =
        (topRead C E F n).hom ((b.app (op ⦋n⦌)).hom x)) : a = b := by
  apply (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).functor.map_injective
  change (normalizedMooreComplex _).map a = (normalizedMooreComplex _).map b
  rw [← cancel_mono (iso C E F).hom]
  ext n : 1
  rw [← cancel_mono (read (C.hom E F) n)]
  have he : a.app (op ⦋n⦌) ≫ topRead C E F n = b.app (op ⦋n⦌) ≫ topRead C E F n :=
    ModuleCat.hom_ext (LinearMap.ext (h n))
  simp only [topRead, ← Category.assoc, project_naturality] at he
  have hp := congrArg (fun f => includeN Y n ≫ f) he
  simp only [← Category.assoc, includeN_project, Category.id_comp] at hp
  exact hp


end GLCAmitsurIntrinsic
