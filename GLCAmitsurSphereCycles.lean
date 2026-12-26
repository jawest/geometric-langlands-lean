import GLCAmitsurTurnsCut

/-! Moore two-spheres over a commutative ring. The field-only HigherMoore comparison cannot apply to integral coefficients. The kernel calculations follow the private helpers of GLCAmitsurLoopMoore. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong GLCAmitsurLoop GLCDoldKanLoop Simplicial
open CategoryTheory.Abelian.DoldKan (N)
namespace GLCAmitsurSphere
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}
variable (P : SimplicialObject (ModuleCat.{u} A))

open AlgebraicTopology NormalizedMooreComplex

private abbrev chains := Abelian.DoldKan.N.obj P
private abbrev inc (n : ℕ) : (chains P).X n ⟶ P _⦋n⦌ := (objX P n).arrow

private theorem inc_injective (n : ℕ) : Function.Injective (inc P n).hom :=
  (ModuleCat.mono_iff_injective (objX P n).arrow).mp inferInstance

private theorem higher_face (n : ℕ) (x : (chains P).X (n + 1)) (i : Fin (n + 1)) :
    (P.δ i.succ).hom ((inc P (n + 1)).hom x) = 0 := by
  have h : (objX P (n + 1)).arrow ≫ P.δ i.succ = 0 := by
    rw [objX_add_one, ← Subobject.factorThru_arrow _ _
      (Subobject.finset_inf_arrow_factors Finset.univ _ i (Finset.mem_univ i)),
      Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

/-- Lift a simplex into the intersection of kernels using its span map. -/
private theorem lift_simplex (n : ℕ) (x : P _⦋n + 1⦌)
    (hx : ∀ i : Fin (n + 1), (P.δ i.succ).hom x = 0) :
    ∃ a : (chains P).X (n + 1), (inc P (n + 1)).hom a = x := by
  let f : ModuleCat.of A A ⟶ P _⦋n + 1⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton A _ x)
  have hf : (objX P (n + 1)).Factors f := by
    rw [objX_add_one, Subobject.finset_inf_factors]
    intro i _
    apply kernelSubobject_factors
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (P.δ i.succ).hom (r • x) = 0
    rw [map_smul, hx, smul_zero]
  refine ⟨((objX P (n + 1)).factorThru f hf).hom 1, ?_⟩
  change ((objX P (n + 1)).factorThru f hf ≫ (objX P (n + 1)).arrow).hom 1 = x
  rw [Subobject.factorThru_arrow]
  exact LinearMap.toSpanSingleton_one A _ x

private theorem first_face (n : ℕ) (x : (chains P).X (n + 1)) :
    (inc P n).hom (((chains P).d (n + 1) n).hom x) =
      (P.δ 0).hom ((inc P (n + 1)).hom x) := by
  have h : ((normalizedMooreComplex _).obj P).d (n + 1) n ≫ (objX P n).arrow =
      (objX P (n + 1)).arrow ≫ P.δ 0 := by
    rw [normalizedMooreComplex_objD]
    cases n <;> simp [objD, objX]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h


variable {I : Type*} {c : ComplexShape I}

theorem realizeCycle (C : HomologicalComplex (ModuleCat.{u} A) c)
    (i j : I) (h : c.Rel i j) (x : C.X i) (hx : C.d i j x = 0) :
    ∃ z : C.cycles i, C.iCycles i z = x := by
  let S := ShortComplex.mk _ _ (C.iCycles_d i j)
  have he : S.Exact := S.exact_of_f_is_kernel (C.cyclesIsKernel i j (ComplexShape.next_eq' _ h))
  exact S.moduleCat_exact_iff.mp he x hx

theorem boundary (C : HomologicalComplex (ModuleCat.{u} A) c)
    (i j : I) (h : c.Rel i j) (z : C.cycles j) :
    C.homologyπ j z = 0 ↔ ∃ y : C.X i, C.d i j y = C.iCycles j z := by
  let S := ShortComplex.mk _ _ (C.toCycles_comp_homologyπ i j)
  have e : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel i j (ComplexShape.prev_eq' _ h))
  have t (y : C.X i) : C.iCycles j (C.toCycles i j y) = C.d i j y :=
    ConcreteCategory.congr_hom (C.toCycles_i _ _) y
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := S.moduleCat_exact_iff.mp e z hz
    exact ⟨y,(t y).symm.trans (congrArg (C.iCycles j) hy)⟩
  · rintro ⟨y,hy⟩
    have he : C.toCycles i j y = z :=
      (ModuleCat.mono_iff_injective _).mp inferInstance ((t y).trans hy)
    rw [← he]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ i j) y

def spheres : Submodule A (P _⦋2⦌) where
  carrier := {x | ∀ i : Fin 3, D P i x = 0}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy i := by rw [map_add,hx i,hy i,add_zero]
  smul_mem' a x hx i := by rw [map_smul,hx i,smul_zero]

def identify : (N.obj P).cycles 2 ≃ₗ[A] spheres P := by
  let m := (N.obj P).iCycles 2 ≫ inc P 2
  have hm (a : (N.obj P).cycles 2) : m.hom a ∈ spheres P := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change (P.δ 0).hom ((inc P (1+1)).hom (((N.obj P).iCycles 2).hom a)) = 0
      have z : ((chains P).d (1+1) 1).hom (((N.obj P).iCycles 2).hom a) = 0 :=
        ConcreteCategory.congr_hom ((N.obj P).iCycles_d 2 1) a
      rw [← first_face P 1,z,map_zero]
    | succ j => exact higher_face P 1 _ j
  apply LinearEquiv.ofBijective (m.hom.codRestrict _ hm)
  constructor
  · exact fun _ _ e => (ModuleCat.mono_iff_injective m).mp inferInstance (congrArg Subtype.val e)
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := lift_simplex P 1 x (fun i => hx i.succ)
    have z : ((chains P).d (1+1) 1).hom a = 0 := by
      apply inc_injective P 1
      rw [first_face,ha,map_zero]
      exact hx 0
    obtain ⟨v,hv⟩ := realizeCycle (N.obj P) 2 1 rfl a z
    exact ⟨v,Subtype.ext ((congrArg (inc P 2) hv).trans ha)⟩

def cls : spheres P →ₗ[A] (N.obj P).homology 2 :=
  ((N.obj P).homologyπ 2).hom.comp (identify P).symm.toLinearMap

theorem onto : Function.Surjective (cls P) :=
  ((ModuleCat.epi_iff_surjective ((N.obj P).homologyπ 2)).mp inferInstance).comp
    (identify P).symm.surjective

abbrev face (i : Fin 4) := (P.δ i).hom

theorem bounds (x : spheres P) :
    cls P x = 0 ↔ ∃ t : P _⦋3⦌, face P 0 t = x.val ∧ ∀ i : Fin 3, face P i.succ t = 0 := by
  obtain ⟨a,rfl⟩ := (identify P).surjective x
  simp only [cls,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  refine (boundary (N.obj P) 3 2 rfl a).trans ?_
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨(inc P 3).hom v,?_,higher_face P 2 v⟩
    exact (first_face P 2 v).symm.trans (congrArg (inc P 2) hv)
  · rintro ⟨t,h₀,h⟩
    obtain ⟨v,rfl⟩ := lift_simplex P 2 t h
    exact ⟨v,inc_injective P 2 ((first_face P 2 v).trans h₀)⟩

def send {Q : SimplicialObject (ModuleCat.{u} A)} (g : P ⟶ Q) :
    spheres P →ₗ[A] spheres Q := by
  let m := (g.app (Opposite.op ⦋2⦌)).hom.comp (spheres P).subtype
  refine m.codRestrict _ (fun x i => ?_)
  change (g.app _ ≫ Q.δ i).hom x.val = 0
  rw [← SimplicialObject.δ_naturality]
  change (g.app _).hom (D P i x.val) = 0
  rw [x.property i,map_zero]

theorem natural {Q : SimplicialObject (ModuleCat.{u} A)} (g : P ⟶ Q) (x : spheres P) :
    homologyMap (N.map g) 2 (cls P x) = cls Q (send P g x) := by
  obtain ⟨a,rfl⟩ := (identify P).surjective x
  have hi : (N.map g).f 2 ≫ inc Q 2 = inc P 2 ≫ g.app (Opposite.op ⦋2⦌) := by
    change (NormalizedMooreComplex.map g).f 2 ≫ _ = _
    rw [NormalizedMooreComplex.map_f, Subobject.factorThru_arrow]
  have hm : send P g (identify P a) = identify Q (cyclesMap (N.map g) 2 a) := by
    apply Subtype.ext
    change ((N.obj P).iCycles 2 ≫ inc P 2 ≫ g.app _).hom a =
      (cyclesMap (N.map g) 2 ≫ (N.obj Q).iCycles 2 ≫ inc Q 2).hom a
    rw [← hi,← Category.assoc,← Category.assoc,cyclesMap_i]
  rw [hm]
  simp only [cls,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (homologyπ_naturality (N.map g) 2) a

end GLCAmitsurSphere
