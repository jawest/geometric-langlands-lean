import GLCDgComplexes
import GLCMappingSimplicial
import GLCAlexanderWhitneyTotal

/-!
# Composition on the good truncations of dg Hom complexes

Use homological degree p for cochains of degree −p. In the tensor product
put the later arrow first, so the sign on the earlier arrow's differential
is (−1)^p. At degree zero the target is the module of cocycles.
-/

open CategoryTheory MonoidalCategory ComplexShape Preadditive Limits
open scoped TensorProduct
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations

open AlexanderWhitney

namespace TruncatedHom

variable {R : Type u} [CommRing R] {p q n : ℕ}

section Inclusion

variable (K : CochainComplex (ModuleCat.{u} R) ℤ)

private theorem boundary : embeddingDownNat.BoundaryLE 0 :=
  embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
    (by intro i; change -(i : ℤ) ≠ 1; omega)

private theorem interior (i : ℕ) : ¬ embeddingDownNat.BoundaryLE (i + 1) :=
  embeddingDownNat.not_boundaryLE_prev (show (down ℕ).Rel (i + 1) i from rfl)

private abbrev atZero :=
  K.truncLE'XIsoCycles embeddingDownNat (i := 0) (i' := 0) rfl boundary

/-- Positive degrees of the good truncation are unchanged. -/
def atSucc (i : ℕ) :=
  K.truncLE'XIso embeddingDownNat (i := i + 1) (i' := -((i + 1 : ℕ) : ℤ)) rfl (interior i)

/-- Read a truncated chain as a cochain, including the cycles in degree zero. -/
def read : ∀ i : ℕ, (K.truncLE' embeddingDownNat).X i ⟶ K.X (-(i : ℤ))
  | 0 => (atZero K).hom ≫ K.iCycles 0
  | i + 1 => (atSucc K i).hom

instance read_mono (i : ℕ) : Mono (read K i) := by
  cases i <;> unfold read <;> infer_instance

theorem read_closed : read K 0 ≫ K.d 0 1 = 0 := by
  rw [read, Category.assoc, HomologicalComplex.iCycles_d, comp_zero]

theorem read_d (i : ℕ) :
    (K.truncLE' embeddingDownNat).d (i + 1) i ≫ read K i =
      read K (i + 1) ≫ K.d (-((i + 1 : ℕ) : ℤ)) (-(i : ℤ)) := by
  cases i with
  | zero =>
    rw [K.truncLE'_d_eq_toCycles embeddingDownNat (show (down ℕ).Rel 1 0 from rfl)
      (i' := -1) (j' := 0) rfl rfl boundary]
    change (_ ≫ _ ≫ (atZero K).inv) ≫ (atZero K).hom ≫ K.iCycles 0 = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.toCycles_i]
    rfl
  | succ i =>
    rw [K.truncLE'_d_eq embeddingDownNat (show (down ℕ).Rel (i + 1 + 1) (i + 1) from rfl)
      (i' := -((i + 1 + 1 : ℕ) : ℤ)) (j' := -((i + 1 : ℕ) : ℤ)) rfl rfl (interior i)]
    change (_ ≫ _ ≫ (atSucc K i).inv) ≫ (atSucc K i).hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

end Inclusion

variable {X : Type v} (C : DgModel.{u,u,v} R X) (x y z : X)

/-- Connective Hom chains with the cocycle boundary in degree zero. -/
abbrev obj (x y : X) := (C.hom x y).truncLE' embeddingDownNat

private def raw (h : p + q = n) :
    tensorObj ((obj C y z).X p) ((obj C x y).X q) ⟶ (C.hom x z).X (-(n : ℤ)) :=
  ModuleCat.ofHom (TensorProduct.lift
    ((C.comp (x := x) (y := y) (z := z)
      (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega)).flip.compl₁₂
        (read (C.hom y z) p).hom (read (C.hom x y) q).hom))

private theorem raw_tmul (h : p + q = n) (g : (obj C y z).X p) (f : (obj C x y).X q) :
    (raw C x y z h).hom (g ⊗ₜ[R] f) =
      C.comp (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega)
        ((read (C.hom x y) q).hom f) ((read (C.hom y z) p).hom g) := rfl

private theorem closed {a b : X} (f : (obj C a b).X 0) :
    ((C.hom a b).d 0 1).hom ((read (C.hom a b) 0).hom f) = 0 :=
  congrArg (fun v => ModuleCat.Hom.hom v f) (read_closed (C.hom a b))

/-- Composing two degree-zero cycles again gives a cycle. -/
private theorem raw_closed :
    raw C x y z (show 0 + 0 = 0 from rfl) ≫ (C.hom x z).d 0 1 = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro g f
  change ((C.hom x z).d 0 1).hom
    (C.comp (show (0 : ℤ) + 0 = 0 from rfl)
      ((read (C.hom x y) 0).hom f) ((read (C.hom y z) 0).hom g)) = 0
  erw [C.leibniz, closed C f, closed C g, map_zero, map_zero, LinearMap.zero_apply,
    smul_zero, add_zero]

private def componentLift (h : p + q = n) :
    {v : tensorObj ((obj C y z).X p) ((obj C x y).X q) ⟶ (obj C x z).X n //
      v ≫ read (C.hom x z) n = raw C x y z h} := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    refine ⟨(C.hom x z).liftCycles (raw C x y z h) 1
      ((up ℤ).next_eq' (by decide : (up ℤ).Rel 0 1)) (raw_closed C x y z) ≫
        (atZero (C.hom x z)).inv, ?_⟩
    erw [read, Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.liftCycles_i]
  | succ n =>
    refine ⟨raw C x y z h ≫ (atSucc (C.hom x z) n).inv, ?_⟩
    rw [read, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Composition in bidegree (p,q) lands in the actual good truncation. -/
def component (h : p + q = n) :
    tensorObj ((obj C y z).X p) ((obj C x y).X q) ⟶ (obj C x z).X n :=
  (componentLift C x y z h).val

private theorem component_read (h : p + q = n) :
    component C x y z h ≫ read (C.hom x z) n = raw C x y z h :=
  (componentLift C x y z h).property

local instance : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.add_whiskerRight f g

local instance (A : ModuleCat.{u} R) :
    ((curriedTensor (ModuleCat R)).obj A).Additive :=
  inferInstanceAs (tensorLeft A).Additive

private theorem tensor_cancel {K L M N : ChainComplex (ModuleCat.{u} R) ℕ}
    (a : K ≅ L) (b : M ≅ N) :
    totalTensorMap a.inv b.inv ≫ totalTensorMap a.hom b.hom = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n at h
  change summand L N h ≫ _ = summand L N h ≫ _
  have ha : a.inv.f p ≫ a.hom.f p = 𝟙 _ := HomologicalComplex.congr_hom a.inv_hom_id p
  have hb : b.inv.f q ≫ b.hom.f q = 𝟙 _ := HomologicalComplex.congr_hom b.inv_hom_id q
  rw [← Category.assoc, summand_naturality, Category.assoc, summand_naturality,
    ← Category.assoc, ← tensor_comp, ha, hb, tensor_id, Category.id_comp, Category.comp_id]

local notation "T" => curriedTensor (ModuleCat R)
local notation "G" => obj C y z
local notation "F₁" => obj C x y
local notation "H" => obj C x z

/-- Assemble composition by the coproduct property of the tensor total. -/
def degree (n : ℕ) : (totalTensor G F₁).X n ⟶ (H).X n :=
  HomologicalComplex.mapBifunctorDesc (K₁ := G) (K₂ := F₁) (F := T) (c := down ℕ)
    (j := n) (fun _ _ h => component C x y z h)

theorem summand_degree (h : p + q = n) :
    summand G F₁ h ≫ degree C x y z n = component C x y z h := by
  rw [summand, HomologicalComplex.ιTensorObj, degree, HomologicalComplex.ι_mapBifunctorDesc]

theorem degree_tmul (h : p + q = n) (g : (G).X p) (f : (F₁).X q) :
    (summand G F₁ h ≫ degree C x y z n ≫ read (C.hom x z) n).hom (g ⊗ₜ[R] f) =
      C.comp (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega)
        ((read (C.hom x y) q).hom f) ((read (C.hom y z) p).hom g) := by
  rw [← Category.assoc, summand_degree, component_read, raw_tmul]

open HomologicalComplex.mapBifunctor

private theorem first_term (h : p + q = n + 1) (g : (G).X p) (f : (F₁).X q)
    {b : ℤ} (hb : -(p : ℤ) + 1 = b) :
    (summand G F₁ h ≫ D₁ G F₁ T (down ℕ) (n + 1) n ≫
      degree C x y z n ≫ read (C.hom x z) n).hom (g ⊗ₜ[R] f) =
    C.comp (show -(q : ℤ) + b = -(n : ℤ) by omega)
      ((read (C.hom x y) q).hom f)
      (((C.hom y z).d (-(p : ℤ)) b).hom ((read (C.hom y z) p).hom g)) := by
  rw [← Category.assoc, summand, HomologicalComplex.ιTensorObj, ι_D₁]
  cases p with
  | zero =>
    have : b = 1 := by omega
    subst this
    rw [d₁_eq_zero _ _ _ _ _ _ _ (by decide), zero_comp]
    erw [closed C g, map_zero]
    rfl
  | succ p =>
    have : b = -(p : ℤ) := by omega
    subst this
    have h' : p + q = n := by omega
    rw [d₁_eq _ _ _ _ (show (down ℕ).Rel (p + 1) p from rfl) q n h']
    have hi : ((T).map ((G).d (p + 1) p)).app ((F₁).X q) =
        ((G).d (p + 1) p ⊗ 𝟙 ((F₁).X q)) := (tensorHom_id _ _).symm
    rw [hi]
    rw [show (down ℕ).ε₁ (down ℕ) (down ℕ) (p + 1, q) = 1 from rfl]
    rw [one_smul, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
    have hd := congrArg (fun v => ModuleCat.Hom.hom v g) (read_d (C.hom y z) p)
    exact (degree_tmul C x y z h' (((G).d (p + 1) p).hom g) f).trans
      (congrArg (fun t => C.comp (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega)
        ((read (C.hom x y) q).hom f) t) hd)

private theorem second_term (h : p + q = n + 1) (g : (G).X p) (f : (F₁).X q)
    {a : ℤ} (ha : -(q : ℤ) + 1 = a) :
    (summand G F₁ h ≫ D₂ G F₁ T (down ℕ) (n + 1) n ≫
      degree C x y z n ≫ read (C.hom x z) n).hom (g ⊗ₜ[R] f) =
    (-(p : ℤ)).negOnePow • C.comp (show a + -(p : ℤ) = -(n : ℤ) by omega)
      (((C.hom x y).d (-(q : ℤ)) a).hom ((read (C.hom x y) q).hom f))
      ((read (C.hom y z) p).hom g) := by
  rw [← Category.assoc, summand, HomologicalComplex.ιTensorObj, ι_D₂]
  cases q with
  | zero =>
    have : a = 1 := by omega
    subst this
    rw [d₂_eq_zero _ _ _ _ _ _ _ (by decide), zero_comp]
    erw [closed C f, map_zero, LinearMap.zero_apply, smul_zero]
  | succ q =>
    have : a = -(q : ℤ) := by omega
    subst this
    have h' : p + q = n := by omega
    rw [d₂_eq _ _ _ _ p (show (down ℕ).Rel (q + 1) q from rfl) n h',
      show (down ℕ).ε₂ (down ℕ) (down ℕ) (p, q + 1) = (-1 : ℤˣ) ^ p from rfl,
      Int.negOnePow_neg, Units.smul_def, Units.smul_def,
      Int.coe_negOnePow_natCast, Units.val_pow_eq_pow_val, zsmul_comp, Category.assoc]
    have hi : ((T).obj ((G).X p)).map ((F₁).d (q + 1) q) =
        (𝟙 ((G).X p) ⊗ (F₁).d (q + 1) q) := (id_tensorHom _ _).symm
    rw [hi, ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
    have hd := congrArg (fun v => ModuleCat.Hom.hom v f) (read_d (C.hom x y) q)
    exact congrArg (fun t => (-1 : ℤ) ^ p • t)
      ((degree_tmul C x y z h' g (((F₁).d (q + 1) q).hom f)).trans
        (congrArg (fun t => C.comp (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega)
          t ((read (C.hom y z) p).hom g)) hd))

private theorem leibniz {a b c t : ℤ} (f : (C.hom x y).X a) (g : (C.hom y z).X b)
    (h : a + b = c) (ht : c + 1 = t) :
    ((C.hom x z).d c t).hom (C.comp h f g) =
      C.comp (show a + (b + 1) = t by omega) f (((C.hom y z).d b (b + 1)).hom g) +
        b.negOnePow • C.comp (show (a + 1) + b = t by omega)
          (((C.hom x y).d a (a + 1)).hom f) g := by
  subst t
  exact C.leibniz f g h

/-- Differential compatibility in all degrees, including both endpoints
of the tensor sum. -/
theorem degree_comm (n : ℕ) :
    degree C x y z (n + 1) ≫ (H).d (n + 1) n =
      (totalTensor G F₁).d (n + 1) n ≫ degree C x y z n := by
  rw [← cancel_mono (read (C.hom x z) n), Category.assoc, Category.assoc, read_d]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n + 1 at h
  change summand G F₁ h ≫ _ = summand G F₁ h ≫
    (D₁ G F₁ T (down ℕ) (n + 1) n + D₂ G F₁ T (down ℕ) (n + 1) n) ≫ _
  rw [add_comp, comp_add, ← Category.assoc (degree C x y z (n + 1)),
    ← Category.assoc (summand G F₁ h)]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro g f
  erw [ModuleCat.hom_add, LinearMap.add_apply, first_term C x y z h g f rfl,
    second_term C x y z h g f rfl, ModuleCat.hom_comp, LinearMap.comp_apply, degree_tmul]
  exact leibniz C x y z _ _ _ (by omega)

/-- Composition of connective dg Hom complexes as a chain map on the
total tensor complex. The first tensor factor is the later arrow. -/
def comp : totalTensor G F₁ ⟶ H where
  f := degree C x y z
  comm' i j := by
    rintro (rfl : j + 1 = i)
    exact degree_comm C x y z j

end TruncatedHom

section Mapping
variable {A : Type v} [Category.{u} A] [Preadditive A]
  (R : Type u) [CommRing R] [Linear R A] (E F G : CochainComplex A ℤ)

/-- The project's good-truncated linear Hom complex on a pair of objects. -/
abbrev mappingChainObj := (mappingChains (A := A) R).obj (Opposite.op E, F)

/-- Composition on the tensor total of the actual truncated mapping complexes.
The first tensor factor maps F to G and the second maps E to F. -/
def mappingChainsComp :
    totalTensor (mappingChainObj R F G) (mappingChainObj R E F) ⟶ mappingChainObj R E G :=
  TruncatedHom.comp (cochainDgModel R) E F G

open TruncatedHom CochainComplex.HomComplex

/-- The value on each summand is Mathlib's cochain composition. -/
theorem mappingChainsComp_tmul {p q n : ℕ} (h : p + q = n)
    (g : (mappingChainObj R F G).X p) (f : (mappingChainObj R E F).X q) :
    (summand (mappingChainObj R F G) (mappingChainObj R E F) h ≫
      (mappingChainsComp R E F G).f n ≫ read (linearHomComplex R E G) n).hom (g ⊗ₜ[R] f) =
    Cochain.comp ((read (linearHomComplex R E F) q).hom f)
      ((read (linearHomComplex R F G) p).hom g)
      (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega) :=
  degree_tmul (cochainDgModel R) E F G h g f

/-- A degree −1 cochain as a degree-one element of the good truncation. -/
def mappingOne (f : Cochain E F (-1)) : (mappingChainObj R E F).X 1 :=
  (atSucc (linearHomComplex R E F) 0).inv.hom f

theorem read_mappingOne (f : Cochain E F (-1)) :
    (read (linearHomComplex R E F) 1).hom (mappingOne R E F f) = f :=
  congrArg (fun v => ModuleCat.Hom.hom v f) (atSucc (linearHomComplex R E F) 0).inv_hom_id

/-- On the (1,1) summand, first taking the signed tensor boundary and then
composing recovers the degree −2 cochain differential of the composite. -/
theorem mappingChainsComp_boundary (g : Cochain F G (-1)) (f : Cochain E F (-1)) :
    (summand (mappingChainObj R F G) (mappingChainObj R E F) (show 1 + 1 = 2 from rfl) ≫
      (totalTensor (mappingChainObj R F G) (mappingChainObj R E F)).d 2 1 ≫
      (mappingChainsComp R E F G).f 1 ≫ read (linearHomComplex R E G) 1).hom
        (mappingOne R F G g ⊗ₜ[R] mappingOne R E F f) =
      δ (-2) (-1) (f.comp g (by decide)) := by
  rw [← Category.assoc _ ((mappingChainsComp R E F G).f 1),
    ← (mappingChainsComp R E F G).comm, Category.assoc]
  erw [read_d (linearHomComplex R E G) 1, ← Category.assoc ((mappingChainsComp R E F G).f 2),
    ← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, mappingChainsComp_tmul,
    read_mappingOne, read_mappingOne]
  rfl

/-- The existing comparison from normalized simplicial mapping modules to
good-truncated Hom chains. -/
abbrev mappingChainIso :
    chains ((simplicialMapping R).obj (Opposite.op E, F)) ≅ mappingChainObj R E F :=
  (simplicialMappingNormalization R).app (Opposite.op E, F)

/-- Transport the product to normalized Moore chains. This map is defined
on a tensor of chain complexes. -/
def normalizedMappingComp :
    totalTensor (chains ((simplicialMapping R).obj (Opposite.op F, G)))
      (chains ((simplicialMapping R).obj (Opposite.op E, F))) ⟶
    chains ((simplicialMapping R).obj (Opposite.op E, G)) :=
  totalTensorMap (mappingChainIso R F G).hom (mappingChainIso R E F).hom ≫
    mappingChainsComp R E F G ≫ (mappingChainIso R E G).inv

theorem normalizedMappingComp_compare :
    totalTensorMap (mappingChainIso R F G).inv (mappingChainIso R E F).inv ≫
      normalizedMappingComp R E F G ≫ (mappingChainIso R E G).hom =
        mappingChainsComp R E F G := by
  rw [normalizedMappingComp, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, tensor_cancel, Category.id_comp]

end Mapping
end GLCFoundations
