import GLCMappingMoore

/-! All positive dimensions. The private helpers below follow GLCMappingMoore
(the degree-one API does not export its cycles model). -/

open CategoryTheory Limits Simplicial
open AlgebraicTopology NormalizedMooreComplex

set_option warningAsError true

noncomputable section

universe u

namespace GLCFoundations.HigherMoore

variable {k : Type u} [Field k] (X : SimplicialObject (ModuleCat.{u} k))

private abbrev chains := Abelian.DoldKan.N.obj X
private abbrev inc (n : ℕ) : (chains X).X n ⟶ X _⦋n⦌ := (objX X n).arrow

private theorem inc_injective (n : ℕ) : Function.Injective (inc X n).hom :=
  (ModuleCat.mono_iff_injective (objX X n).arrow).mp inferInstance

private theorem higher_face (n : ℕ) (x : (chains X).X (n + 1)) (i : Fin (n + 1)) :
    (X.δ i.succ).hom ((inc X (n + 1)).hom x) = 0 := by
  have h : (objX X (n + 1)).arrow ≫ X.δ i.succ = 0 := by
    rw [objX_add_one, ← Subobject.factorThru_arrow _ _
      (Subobject.finset_inf_arrow_factors Finset.univ _ i (Finset.mem_univ i)),
      Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

/-- Lift a simplex into the intersection of kernels using its span map. -/
private theorem lift_simplex (n : ℕ) (x : X _⦋n + 1⦌)
    (hx : ∀ i : Fin (n + 1), (X.δ i.succ).hom x = 0) :
    ∃ a : (chains X).X (n + 1), (inc X (n + 1)).hom a = x := by
  let f : ModuleCat.of k k ⟶ X _⦋n + 1⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have hf : (objX X (n + 1)).Factors f := by
    rw [objX_add_one, Subobject.finset_inf_factors]
    intro i _
    apply kernelSubobject_factors
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (X.δ i.succ).hom (r • x) = 0
    rw [map_smul, hx, smul_zero]
  refine ⟨((objX X (n + 1)).factorThru f hf).hom 1, ?_⟩
  change ((objX X (n + 1)).factorThru f hf ≫ (objX X (n + 1)).arrow).hom 1 = x
  rw [Subobject.factorThru_arrow]
  exact LinearMap.toSpanSingleton_one k _ x

private theorem first_face (n : ℕ) (x : (chains X).X (n + 1)) :
    (inc X n).hom (((chains X).d (n + 1) n).hom x) =
      (X.δ 0).hom ((inc X (n + 1)).hom x) := by
  have h : ((normalizedMooreComplex _).obj X).d (n + 1) n ≫ (objX X n).arrow =
      (objX X (n + 1)).arrow ≫ X.δ 0 := by
    rw [normalizedMooreComplex_objD]
    cases n <;> simp [objD, objX]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

private abbrev short (n : ℕ) := (chains X).sc' (n + 1) n n.pred
private abbrev cycles (n : ℕ) := LinearMap.ker (short X n).g.hom

private def comparison (n : ℕ) :
    (chains X).homology n ≅ (short X n).moduleCatHomology :=
  (chains X).homologyIsoSc' (n + 1) n n.pred (ChainComplex.prev ℕ n)
    (by cases n with
        | zero => exact ChainComplex.next_nat_zero
        | succ i => exact ChainComplex.next_nat_succ i) ≪≫
    (short X n).moduleCatHomologyIso

private def project (n : ℕ) : cycles X n →ₗ[k] (chains X).homology n :=
  (comparison X n).inv.hom.comp (short X n).moduleCatHomologyπ.hom

private theorem project_surjective (n : ℕ) : Function.Surjective (project X n) :=
  (comparison X n).symm.toLinearEquiv.surjective.comp
    (LinearMap.range (short X n).moduleCatToCycles).mkQ_surjective

private theorem project_eq_iff (n : ℕ) (x y : cycles X n) :
    project X n x = project X n y ↔
      ∃ t : X _⦋n + 1⦌, (∀ i : Fin (n + 1), (X.δ i.succ).hom t = 0) ∧
        (X.δ 0).hom t = (inc X n).hom x.val - (inc X n).hom y.val := by
  change (comparison X n).symm.toLinearEquiv (Submodule.Quotient.mk x) =
    (comparison X n).symm.toLinearEquiv (Submodule.Quotient.mk y) ↔ _
  rw [(comparison X n).symm.toLinearEquiv.injective.eq_iff, Submodule.Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(inc X (n + 1)).hom a, higher_face X n a, ?_⟩
    rw [← first_face, ← map_sub]
    exact congrArg (inc X n).hom (congrArg Subtype.val ha)
  · rintro ⟨t, ht, he⟩
    obtain ⟨a, rfl⟩ := lift_simplex X n t ht
    refine ⟨a, Subtype.ext (inc_injective X n ?_)⟩
    change (inc X n).hom (((chains X).d (n + 1) n).hom a) =
      (inc X n).hom (x.val - y.val)
    rw [first_face, map_sub, he]
private def cycleIso (n : ℕ) :
    (chains X).cycles n ≅ ModuleCat.of k (cycles X n) :=
  (chains X).cyclesIsoSc' (n + 1) n n.pred (ChainComplex.prev ℕ n)
    (by cases n with
        | zero => exact ChainComplex.next_nat_zero
        | succ i => exact ChainComplex.next_nat_succ i) ≪≫
    (short X n).moduleCatCyclesIso

private theorem cycleIso_val (n : ℕ) (a : (chains X).cycles n) :
    ((cycleIso X n).hom.hom a).val = ((chains X).iCycles n).hom a := by
  have hi : (cycleIso X n).hom ≫ ModuleCat.ofHom (cycles X n).subtype =
      (chains X).iCycles n := by
    dsimp only [cycleIso, Iso.trans_hom, cycles]
    rw [Category.assoc, ShortComplex.moduleCatCyclesIso_hom_subtype]
    apply HomologicalComplex.cyclesIsoSc'_hom_iCycles
  exact congrArg (fun f => ModuleCat.Hom.hom f a) hi

private theorem project_cycleIso (n : ℕ) (a : (chains X).cycles n) :
    project X n ((cycleIso X n).hom.hom a) = ((chains X).homologyπ n).hom a := by
  have hp : (chains X).homologyπ n ≫ (comparison X n).hom =
      (cycleIso X n).hom ≫ (short X n).moduleCatHomologyπ := by
    dsimp only [cycleIso, comparison, Iso.trans_hom]
    rw [← Category.assoc, HomologicalComplex.π_homologyIsoSc'_hom,
      Category.assoc, ShortComplex.π_moduleCatCyclesIso_hom, Category.assoc]
  apply (comparison X n).toLinearEquiv.injective
  change (((cycleIso X n).hom ≫ (short X n).moduleCatHomologyπ ≫
    (comparison X n).inv ≫ (comparison X n).hom).hom a) =
      ((chains X).homologyπ n ≫ (comparison X n).hom).hom a
  rw [Iso.inv_hom_id, Category.comp_id, hp]
variable {n : ℕ}

def closed (n : ℕ) : Submodule k (X _⦋n+1⦌) where
  carrier := {x | ∀ i : Fin (n+2), (X.δ i).hom x = 0}
  zero_mem' _ := map_zero _
  add_mem' {a b} ha hb i := by rw [map_add, ha i, hb i, add_zero]
  smul_mem' r a ha i := by rw [map_smul, ha i, smul_zero]

private def identify (n : ℕ) : cycles X (n+1) ≃ₗ[k] closed X n := by
  let f : cycles X (n+1) →ₗ[k] X _⦋n+1⦌ :=
    (inc X (n+1)).hom.comp (cycles X (n+1)).subtype
  have hf (x : cycles X (n+1)) : f x ∈ closed X n := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change (X.δ 0).hom ((inc X (n+1)).hom x.val) = 0
      have hx : ((chains X).d (n+1) n).hom x.val = 0 := x.property
      rw [← first_face X n, hx, map_zero]
    | succ j => exact higher_face X n x.val j
  apply LinearEquiv.ofBijective (f.codRestrict _ hf)
  constructor
  · exact fun _ _ h => Subtype.ext (inc_injective X _ (congrArg Subtype.val h))
  · rintro ⟨e,he⟩
    obtain ⟨a,ha⟩ := lift_simplex X n e (fun i => he i.succ)
    refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
    change ((chains X).d (n+1) n).hom a = 0
    apply inc_injective X n
    rw [first_face,ha,map_zero]
    exact he 0

def cls (n : ℕ) : closed X n →ₗ[k] (Abelian.DoldKan.N.obj X).homology (n+1) :=
  (project X (n+1)).comp (identify X n).symm.toLinearMap

theorem onto (n : ℕ) : Function.Surjective (cls X n) :=
  (project_surjective X (n+1)).comp (identify X n).symm.surjective

def send {Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y) (n : ℕ) :
    closed X n →ₗ[k] closed Y n := by
  let m := (f.app (Opposite.op (SimplexCategory.mk (n+1)))).hom.comp (closed X n).subtype
  refine m.codRestrict (closed Y n) (fun x i => ?_)
  change (f.app _ ≫ Y.δ i).hom x.val = 0
  rw [← SimplicialObject.δ_naturality]
  change (f.app _).hom ((X.δ i).hom x.val) = 0
  rw [x.property i, map_zero]

theorem natural {Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y)
    (x : closed X n) :
    (HomologicalComplex.homologyMap (Abelian.DoldKan.N.map f) (n+1)).hom (cls X n x) =
      cls Y n (send X f n x) := by
  let g := Abelian.DoldKan.N.map f
  have hi : g.f (n+1) ≫ inc Y (n+1) = inc X (n+1) ≫ f.app (Opposite.op (SimplexCategory.mk (n+1))) := by
    change (NormalizedMooreComplex.map f).f (n+1) ≫ _ = _
    rw [NormalizedMooreComplex.map_f, Subobject.factorThru_arrow]
  obtain ⟨x, rfl⟩ := (identify X n).surjective x
  obtain ⟨a, rfl⟩ := (cycleIso X (n+1)).toLinearEquiv.surjective x
  let b := (HomologicalComplex.cyclesMap g (n+1)).hom a
  have hm : send X f n (identify X n ((cycleIso X (n+1)).hom.hom a)) =
      identify Y n ((cycleIso Y (n+1)).hom.hom b) := by
    apply Subtype.ext
    change (inc X (n+1) ≫ f.app _).hom ((cycleIso X (n+1)).hom.hom a).val =
      (inc Y (n+1)).hom ((cycleIso Y (n+1)).hom.hom b).val
    rw [cycleIso_val, cycleIso_val, ← hi]
    change ((chains X).iCycles (n+1) ≫ g.f (n+1) ≫ inc Y (n+1)).hom a =
      (HomologicalComplex.cyclesMap g (n+1) ≫ (chains Y).iCycles (n+1) ≫ inc Y (n+1)).hom a
    rw [HomologicalComplex.cyclesMap_i_assoc]
  change (HomologicalComplex.homologyMap g (n+1)).hom
    (cls X n (identify X n ((cycleIso X (n+1)).hom.hom a))) =
      cls Y n (send X f n (identify X n ((cycleIso X (n+1)).hom.hom a)))
  rw [hm]
  simp only [cls, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [project_cycleIso X (n+1) a, project_cycleIso Y (n+1) b]
  exact congrArg (fun m => ModuleCat.Hom.hom m a)
    (HomologicalComplex.homologyπ_naturality g (n+1))

theorem eq_iff (x y : closed X n) :
    cls X n x = cls X n y ↔ ∃ t : X _⦋n+2⦌,
      (∀ i : Fin (n+2), (X.δ i.succ).hom t = 0) ∧ (X.δ 0).hom t = x.val - y.val := by
  change project X (n+1) ((identify X n).symm x) = project X (n+1) ((identify X n).symm y) ↔ _
  rw [project_eq_iff]
  change (∃ t : X _⦋n+2⦌, (∀ i : Fin (n+2), (X.δ i.succ).hom t = 0) ∧
    (X.δ 0).hom t = (identify X n ((identify X n).symm x)).val -
      (identify X n ((identify X n).symm y)).val) ↔ _
  simp only [LinearEquiv.apply_symm_apply]

end GLCFoundations.HigherMoore
