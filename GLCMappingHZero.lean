import GLCMappingMoore
import GLCDgHZero
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Normalized H₀ of simplicial mapping modules

Identify vertices with chain maps via the Dold–Kan counit and good truncation.
The degree-one differential then identifies equality of vertex classes with
chain homotopy. All naturality statements use ordinary maps of complexes.
-/

open CategoryTheory Limits Simplicial ComplexShape CochainComplex.HomComplex
set_option warningAsError true

noncomputable section

universe u v

namespace GLCFoundations

open Moore

section Truncation

variable {k : Type u} [Field k]
  {K L : CochainComplex (ModuleCat.{u} k) ℤ}
  {X Y : SimplicialObject (ModuleCat.{u} k)}
  (e : Abelian.DoldKan.N.obj X ≅ K.truncLE' embeddingDownNat)

private theorem boundaryZero : embeddingDownNat.BoundaryLE 0 :=
  embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
    (by intro i; change -(i : ℤ) ≠ 1; omega)

private def atZero (K : CochainComplex (ModuleCat.{u} k) ℤ) :=
  K.truncLE'XIsoCycles embeddingDownNat (i := 0) (i' := 0) rfl boundaryZero

private def atOne : (Abelian.DoldKan.N.obj X).X 1 ≅ K.X (-1) :=
  (HomologicalComplex.eval _ (down ℕ) 1).mapIso e ≪≫
    K.truncLE'XIso embeddingDownNat (i := 1) (i' := -1) rfl
      (embeddingDownNat.not_boundaryLE_prev (by decide : (down ℕ).Rel 1 0))

private def vertexCycles : X _⦋0⦌ ≅ K.cycles 0 :=
  (vertexIso X).symm ≪≫ (HomologicalComplex.eval _ (down ℕ) 0).mapIso e ≪≫ atZero K

private def vertexCochain : X _⦋0⦌ ⟶ K.X 0 :=
  (vertexCycles e).hom ≫ K.iCycles 0

private theorem vertexCochain_injective : Function.Injective (vertexCochain e).hom :=
  (ModuleCat.mono_iff_injective _).mp (by unfold vertexCochain; infer_instance)

private theorem vertexCochain_closed (x : X _⦋0⦌) :
    (K.d 0 1).hom ((vertexCochain e).hom x) = 0 := by
  change ((vertexCycles e).hom ≫ K.iCycles 0 ≫ K.d 0 1).hom x = 0
  rw [HomologicalComplex.iCycles_d, comp_zero]
  rfl

private theorem vertexCochain_lift (z : K.X 0) (hz : (K.d 0 1).hom z = 0) :
    ∃ x, (vertexCochain e).hom x = z := by
  let f : ModuleCat.of k k ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ z)
  have hf : f ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (K.d 0 1).hom (r • z) = 0
    rw [map_smul, hz, smul_zero]
  let g := K.liftCycles f 1 ((up ℤ).next_eq' (by decide : (up ℤ).Rel 0 1)) hf
  refine ⟨(g ≫ (vertexCycles e).inv).hom 1, ?_⟩
  change (g ≫ (vertexCycles e).inv ≫ (vertexCycles e).hom ≫ K.iCycles 0).hom 1 = z
  rw [Iso.inv_hom_id_assoc, HomologicalComplex.liftCycles_i]
  exact LinearMap.toSpanSingleton_one k _ z

private theorem vertexCochain_zero :
    (vertexIso X).hom ≫ vertexCochain e = e.hom.f 0 ≫ (atZero K).hom ≫ K.iCycles 0 := by
  change (vertexIso X).hom ≫ ((vertexIso X).inv ≫ e.hom.f 0 ≫ (atZero K).hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

private theorem vertexCochain_d :
    (Abelian.DoldKan.N.obj X).d 1 0 ≫ (vertexIso X).hom ≫ vertexCochain e =
      (atOne e).hom ≫ K.d (-1) 0 := by
  rw [vertexCochain_zero, ← e.hom.comm_assoc,
    K.truncLE'_d_eq_toCycles embeddingDownNat (by decide : (down ℕ).Rel 1 0)
      (i' := -1) (j' := 0) rfl rfl boundaryZero]
  simp only [atZero, Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.toCycles_i]
  rfl

private theorem vertexCochain_natural (e' : Abelian.DoldKan.N.obj Y ≅ L.truncLE' embeddingDownNat)
    (f : X ⟶ Y) (g : K ⟶ L)
    (h : Abelian.DoldKan.N.map f ≫ e'.hom = e.hom ≫ HomologicalComplex.truncLE'Map g embeddingDownNat) :
    f.app (Opposite.op (SimplexCategory.mk 0)) ≫ vertexCochain e' =
      vertexCochain e ≫ g.f 0 := by
  have h₀ := congrArg (fun w => w.f 0) h
  simp only [HomologicalComplex.comp_f] at h₀
  rw [← cancel_epi (vertexIso X).hom, ← Category.assoc, ← vertexIso_naturality,
    Category.assoc, vertexCochain_zero, ← Category.assoc, h₀,
    ← Category.assoc (vertexIso X).hom, vertexCochain_zero,
    HomologicalComplex.truncLE'Map_f_eq_cyclesMap g embeddingDownNat boundaryZero (i' := 0) rfl]
  simp only [atZero, Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.cyclesMap_i]

private theorem vertexCochain_boundary (x y : X _⦋0⦌) :
    vertexClass X x = vertexClass X y ↔
      ∃ a : K.X (-1), (vertexCochain e).hom x = (K.d (-1) 0).hom a + (vertexCochain e).hom y := by
  obtain ⟨x, rfl⟩ := (vertexIso X).toLinearEquiv.surjective x
  obtain ⟨y, rfl⟩ := (vertexIso X).toLinearEquiv.surjective y
  change vertexClass X ((vertexIso X).hom.hom x) = vertexClass X ((vertexIso X).hom.hom y) ↔ _
  rw [vertexClass_eq_iff_d]
  let p := ((vertexIso X).hom ≫ vertexCochain e).hom
  have hp : Function.Injective p :=
    (vertexCochain_injective e).comp (vertexIso X).toLinearEquiv.injective
  have hd (a : (Abelian.DoldKan.N.obj X).X 1) :
      p (((Abelian.DoldKan.N.obj X).d 1 0).hom a) =
        (K.d (-1) 0).hom ((atOne e).hom.hom a) :=
    congrArg (fun f => ModuleCat.Hom.hom f a) (vertexCochain_d e)
  change _ ↔ ∃ a : K.X (-1), p x = (K.d (-1) 0).hom a + p y
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(atOne e).hom.hom a, ?_⟩
    rw [← hd, ha, map_sub, sub_add_cancel]
  · rintro ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := (atOne e).toLinearEquiv.surjective a
    refine ⟨a, hp ?_⟩
    rw [hd, map_sub, ha, add_sub_cancel_right]
    rfl

end Truncation

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] {E F G H : CochainComplex A ℤ}

/-- The actual simplicial mapping module on a pair of complexes. -/
abbrev mappingModule (F G : CochainComplex A ℤ) :=
  (simplicialMapping k).obj (Opposite.op F, G)

private abbrev normalization (F G : CochainComplex A ℤ) :
    Abelian.DoldKan.N.obj (mappingModule k F G) ≅
      (linearHomComplex k F G).truncLE' embeddingDownNat :=
  (simplicialMappingNormalization k).app (Opposite.op F, G)

private def vertexCycle (x : (mappingModule k F G) _⦋0⦌) :
    (cochainDgModel (A := A) k).CyclesZero F G :=
  ⟨(vertexCochain (normalization k F G)).hom x, vertexCochain_closed _ x⟩

private def vertexMap (F G : CochainComplex A ℤ) :
    (mappingModule k F G) _⦋0⦌ →ₗ[k] (F ⟶ G) where
  toFun x := cochainHomOfCycle k (vertexCycle k x)
  map_add' x y := by
    apply Cochain.ofHom_injective
    rw [Cochain.ofHom_add, ofHom_cochainHomOfCycle, ofHom_cochainHomOfCycle,
      ofHom_cochainHomOfCycle]
    exact map_add (vertexCochain (normalization k F G)).hom x y
  map_smul' r x := by
    apply Cochain.ofHom_injective
    rw [ofHom_cochainHomOfCycle, RingHom.id_apply]
    have h : ∀ f : F ⟶ G, Cochain.ofHom (r • f) = r • Cochain.ofHom f := by
      intro f
      apply Cochain.ext₀
      intro p
      rw [Cochain.smul_v, Cochain.ofHom_v, Cochain.ofHom_v]
      rfl
    rw [h, ofHom_cochainHomOfCycle]
    exact map_smul (vertexCochain (normalization k F G)).hom r x

private theorem vertexMap_ofHom (x : (mappingModule k F G) _⦋0⦌) :
    Cochain.ofHom (vertexMap k F G x) = (vertexCochain (normalization k F G)).hom x :=
  ofHom_cochainHomOfCycle k (vertexCycle k x)

/-- Every vertex gives an actual chain map, before quotienting by homotopy. -/
def vertexHomEquiv (F G : CochainComplex A ℤ) :
    (mappingModule k F G) _⦋0⦌ ≃ₗ[k] (F ⟶ G) := by
  apply LinearEquiv.ofBijective (vertexMap k F G)
  constructor
  · intro x y h
    apply vertexCochain_injective (normalization k F G)
    rw [← vertexMap_ofHom, ← vertexMap_ofHom, h]
  · intro f
    obtain ⟨x, hx⟩ := vertexCochain_lift (normalization k F G) (Cochain.ofHom f)
      (cochainCycleOfHom k f).property
    refine ⟨x, Cochain.ofHom_injective ?_⟩
    rw [vertexMap_ofHom]
    exact hx

/-- A map of full Hom complexes acts on vertices by its degree-zero component
when its truncation agrees with the normalized simplicial map. -/
theorem vertexHomEquiv_of_chainMap
    (g : linearHomComplex k F G ⟶ linearHomComplex k E H)
    (f : mappingModule k F G ⟶ mappingModule k E H)
    (h : Abelian.DoldKan.N.map f ≫ ((simplicialMappingNormalization k).app
        (Opposite.op E, H)).hom =
      ((simplicialMappingNormalization k).app (Opposite.op F, G)).hom ≫
        HomologicalComplex.truncLE'Map g embeddingDownNat)
    (x : (mappingModule k F G) _⦋0⦌) :
    Cochain.ofHom (vertexHomEquiv k E H ((f.app (Opposite.op (SimplexCategory.mk 0))).hom x)) =
      (g.f 0).hom (Cochain.ofHom (vertexHomEquiv k F G x)) := by
  have q := vertexCochain_natural (normalization k F G) (normalization k E H) f g h
  change Cochain.ofHom (vertexMap k E H _) = (g.f 0).hom (Cochain.ofHom (vertexMap k F G x))
  rw [vertexMap_ofHom, vertexMap_ofHom]
  exact congrArg (fun a => ModuleCat.Hom.hom a x) q

theorem vertexHomEquiv_naturality (a : E ⟶ F) (b : G ⟶ H) (x : (mappingModule k F G) _⦋0⦌) :
    vertexHomEquiv k E H ((((simplicialMapping k).map (a.op, b)).app
      (Opposite.op (SimplexCategory.mk 0))).hom x) =
      a ≫ vertexHomEquiv k F G x ≫ b := by
  have h := vertexCochain_natural (normalization k F G) (normalization k E H)
    ((simplicialMapping k).map (a.op, b)) (precompose (R := k) (G := G) a ≫ postcompose b)
    ((simplicialMappingNormalization (A := A) k).hom.naturality
      (X := (Opposite.op F, G)) (Y := (Opposite.op E, H)) (a.op, b))
  change vertexMap k E H _ = a ≫ vertexMap k F G x ≫ b
  apply Cochain.ofHom_injective
  rw [← Category.assoc, Cochain.ofHom_comp, Cochain.ofHom_comp,
    vertexMap_ofHom, vertexMap_ofHom]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

/-- Equality in normalized H₀ is precisely chain homotopy of the associated maps. -/
theorem vertexClass_eq_iff_homotopy (x y : (mappingModule k F G) _⦋0⦌) :
    vertexClass (mappingModule k F G) x = vertexClass (mappingModule k F G) y ↔
      Nonempty (Homotopy (vertexHomEquiv k F G x) (vertexHomEquiv k F G y)) :=
  (vertexCochain_boundary (normalization k F G) x y).trans
    (cochainBoundaryRel_iff_homotopy k (vertexCycle k x) (vertexCycle k y))

local notation "KQ" => HomotopyCategory.quotient A (up ℤ)

private def vertexQuotient (F G : CochainComplex A ℤ) :
    (mappingModule k F G) _⦋0⦌ →ₗ[k] ((KQ).obj F ⟶ (KQ).obj G) :=
  ((KQ).mapLinearMap k).comp (vertexHomEquiv k F G).toLinearMap

private theorem vertexQuotient_surjective (F G : CochainComplex A ℤ) :
    Function.Surjective (vertexQuotient k F G) :=
  (KQ).map_surjective.comp (vertexHomEquiv k F G).surjective

private theorem vertexClass_ker (F G : CochainComplex A ℤ) :
    LinearMap.ker (vertexClass (mappingModule k F G)) = LinearMap.ker (vertexQuotient k F G) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← map_zero (vertexClass (mappingModule k F G)),
    ← map_zero (vertexQuotient k F G), vertexClass_eq_iff_homotopy]
  exact ⟨fun h => HomotopyCategory.eq_of_homotopy _ _ h.some,
    fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

/-- Normalized H₀ of the mapping module is canonically the space of morphisms
in the homotopy category. Both are quotients of the same module of vertices. -/
def normalizedHomotopyEquiv (F G : CochainComplex A ℤ) :
    (Abelian.DoldKan.N.obj (mappingModule k F G)).homology 0 ≃ₗ[k]
      ((KQ).obj F ⟶ (KQ).obj G) :=
  ((vertexClass _).quotKerEquivOfSurjective (vertexClass_surjective (mappingModule k F G))).symm.trans
    ((Submodule.quotEquivOfEq _ _ (vertexClass_ker k F G)).trans
      ((vertexQuotient k F G).quotKerEquivOfSurjective (vertexQuotient_surjective k F G)))

/-- The comparison sends each vertex class to the class of its chain map. -/
@[simp]
theorem normalizedHomotopyEquiv_vertex (x : (mappingModule k F G) _⦋0⦌) :
    normalizedHomotopyEquiv k F G (vertexClass (mappingModule k F G) x) =
      (KQ).map (vertexHomEquiv k F G x) := by
  let v := vertexClass (mappingModule k F G)
  let p := v.quotKerEquivOfSurjective (vertexClass_surjective _)
  have h : p.symm (v x) = Submodule.Quotient.mk x := p.symm_apply_apply (Submodule.Quotient.mk x)
  unfold normalizedHomotopyEquiv
  rw [LinearEquiv.trans_apply, h]
  rfl

/-- Simultaneous contravariant source and covariant target naturality. -/
theorem normalizedHomotopyEquiv_naturality (a : E ⟶ F) (b : G ⟶ H)
    (z : (Abelian.DoldKan.N.obj (mappingModule k F G)).homology 0) :
    normalizedHomotopyEquiv k E H ((HomologicalComplex.homologyMap
      (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) 0).hom z) =
      (KQ).map a ≫ normalizedHomotopyEquiv k F G z ≫ (KQ).map b := by
  obtain ⟨x, rfl⟩ := vertexClass_surjective (mappingModule k F G) z
  rw [vertexClass_naturality, normalizedHomotopyEquiv_vertex, normalizedHomotopyEquiv_vertex,
    vertexHomEquiv_naturality, Functor.map_comp, Functor.map_comp]

end GLCFoundations
