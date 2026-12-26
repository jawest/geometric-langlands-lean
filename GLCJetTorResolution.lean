import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! The exact part of a free resolution needed for degree minus one after tensoring.
The basis indices for the first and second free modules are *all* relations and syzygies. -/
namespace GLCJet.Excess
open TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 270000
set_option maxRecDepth 2200
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] (J : Ideal R)

abbrev relations := J →₀ R
def collect : relations J →ₗ[R] J := Finsupp.linearCombination R id
def d₁ : relations J →ₗ[R] R := J.subtype.comp (collect J)
abbrev syzygies := LinearMap.ker (d₁ J) →₀ R
def d₂ : syzygies J →ₗ[R] relations J :=
  (LinearMap.ker (d₁ J)).subtype.comp (Finsupp.linearCombination R id)

theorem collect_basis (a : J) : collect J (Finsupp.single a 1) = a := by
  rw [collect,Finsupp.linearCombination_single,one_smul]; rfl

theorem exact_at_one : Function.Exact (d₂ J) (d₁ J) := by
  intro v
  constructor
  · intro h
    exact ⟨Finsupp.single (⟨v,h⟩ : LinearMap.ker (d₁ J)) 1,by
      rw [d₂,LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul];rfl⟩
  · rintro ⟨w,rfl⟩
    exact (Finsupp.linearCombination R (id : LinearMap.ker (d₁ J) → _) w).property

theorem image : LinearMap.range (d₁ J) = J := by
  ext r
  constructor
  · rintro ⟨w,rfl⟩;exact (collect J w).property
  · intro h
    exact ⟨Finsupp.single (⟨r,h⟩ : J) 1,by rw [d₁,LinearMap.comp_apply,collect_basis];rfl⟩

variable (M : Type u) [AddCommGroup M] [Module R M]

def down : M ⊗[R] relations J →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap.comp ((d₁ J).lTensor M)

def incoming : M ⊗[R] syzygies J →ₗ[R] M ⊗[R] relations J := (d₂ J).lTensor M

theorem down_basis (m : M) (a : J) :
    down J M (m ⊗ₜ[R] Finsupp.single a 1) = a.val • m := by
  rw [down,LinearMap.comp_apply,LinearMap.lTensor_tmul,d₁,LinearMap.comp_apply,collect_basis]
  exact TensorProduct.rid_tmul _ _

theorem collect_zero : (collect J).comp (d₂ J) = 0 := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  exact ((exact_at_one J) _).mpr ⟨w,rfl⟩

theorem kill_incoming (w : M ⊗[R] syzygies J) :
    (collect J).lTensor M (incoming J M w) = 0 := by
  rw [incoming,← LinearMap.lTensor_comp_apply,collect_zero,LinearMap.lTensor_zero];rfl

theorem chain (w : M ⊗[R] syzygies J) : down J M (incoming J M w) = 0 := by
  have e (z : M ⊗[R] relations J) : (d₁ J).lTensor M z =
      J.subtype.lTensor M ((collect J).lTensor M z) := by
    rw [d₁,LinearMap.lTensor_comp_apply]
  rw [down,LinearMap.comp_apply,e,kill_incoming,map_zero,map_zero]

section
variable {A N C : Type u} [AddCommGroup A] [AddCommGroup N] [AddCommGroup C]
  [Module R A] [Module R N] [Module R C] (a : A →ₗ[R] N) (b : N →ₗ[R] C)

def boundaries : Submodule R (LinearMap.ker b) :=
  (LinearMap.range a).comap (LinearMap.ker b).subtype

abbrev middle := ↥(LinearMap.ker b) ⧸ boundaries a b

def cls (z : N) (hz : b z = 0) : middle a b :=
  Submodule.Quotient.mk (⟨z,hz⟩ : LinearMap.ker b)

end

abbrev HminusOne := middle (incoming J M) (down J M)

end
end GLCJet.Excess

/-! Continue the two explicit differentials by taking a free cover of each kernel.
The chain-complex construction follows Mathlib's ProjectiveResolution.of. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.MonoidalCategory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R]

variable {M N : (ModuleCat.{u} R)}

def syz (f : M ⟶ N) : ModuleCat.of R (LinearMap.ker f.hom →₀ R) ⟶ M :=
  ModuleCat.ofHom ((LinearMap.ker f.hom).subtype.comp (Finsupp.linearCombination R id))

theorem syz_zero (f : M ⟶ N) : syz f ≫ f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact (Finsupp.linearCombination R (id : LinearMap.ker f.hom → _) a).property

theorem syz_exact (f : M ⟶ N) :
    (ShortComplex.mk (syz f) f (syz_zero f)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  refine ⟨Finsupp.single (⟨x,hx⟩ : LinearMap.ker f.hom) 1,?_⟩
  change ((LinearMap.ker f.hom).subtype.comp (Finsupp.linearCombination R id)) _ = x
  rw [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul]
  rfl

variable (J : Ideal R)

def freeComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.mk' (ModuleCat.of R R) (ModuleCat.of R (relations J))
    (ModuleCat.ofHom (d₁ J)) (fun f => ⟨_, syz f, syz_zero f⟩)

theorem step_one : (freeComplex J).d 1 0 = ModuleCat.ofHom (d₁ J) := rfl

theorem freeExact (n : ℕ) : (freeComplex J).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  dsimp [freeComplex, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
      ChainComplex.mk', ChainComplex.mk]
  simp only [ChainComplex.of_d]
  match n with
  | 0 => apply syz_exact
  | n + 1 => apply syz_exact

theorem projFree (V : Type u) [AddCommGroup V] [Module R V] [Module.Free R V] :
    Projective (ModuleCat.of R V) := IsProjective.iff_projective.mp inferInstance

theorem freeProjective (n : ℕ) : Projective ((freeComplex J).X n) := by
  obtain (_ | _ | _ | n) := n
  · exact projFree R
  · exact projFree (relations J)
  · exact projFree (syzygies J)
  · apply projFree

variable {D : Type u} [AddCommGroup D] [Module R D] (a : R →ₗ[R] D)
  (he : Function.Exact (d₁ J) a) (hs : Function.Surjective a)

include he in
theorem aug_zero : ModuleCat.ofHom (d₁ J) ≫ ModuleCat.ofHom a = 0 := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun x => (he _).mpr ⟨x,rfl⟩)

def resolve (he : Function.Exact (d₁ J) a) (hs : Function.Surjective a) :
    ProjectiveResolution (ModuleCat.of R D) where
  complex := freeComplex J
  projective := freeProjective J
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom a, aug_zero J a he⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        have e : (ShortComplex.mk (ModuleCat.ofHom (d₁ J)) (ModuleCat.ofHom a) (aug_zero J a he)).Exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          exact fun x hx => (he x).mp hx
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨e,(ModuleCat.epi_iff_surjective _).mpr hs⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [step_one]) (by simp)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply freeExact
      · apply ChainComplex.exactAt_succ_single_obj⟩

end
end GLCJet.Excess

/-! Identify the free-head tensor calculation with Mathlib Tor in the second argument. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.MonoidalCategory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R]

variable (J : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]

def headSC : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (incoming J M)) (ModuleCat.ofHom (down J M))
    (ModuleCat.hom_ext (LinearMap.ext (chain J M)))

theorem range_eq :
    LinearMap.range (headSC J M).moduleCatToCycles = boundaries (incoming J M) (down J M) := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,rfl⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,Subtype.ext hw⟩

def headIso : (headSC J M).homology ≅ ModuleCat.of R (HminusOne J M) :=
  (headSC J M).moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEq _ _ (range_eq J M)).toModuleIso

abbrev tensorFun := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M)

abbrev tensorComplex :=
  ((tensorFun (R := R) M).mapHomologicalComplex _).obj (freeComplex J)

def tensorHead : (tensorComplex J M).sc 1 ≅ headSC J M :=
  (tensorComplex J M).isoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (TensorProduct.rid R M).toModuleIso
      (by simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)
      (by simp only [Iso.refl_hom,Category.id_comp]; rfl)

variable {D : Type u} [AddCommGroup D] [Module R D] (a : R →ₗ[R] D)

def torIso (he : Function.Exact (d₁ J) a) (hs : Function.Surjective a) :
    ((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj (ModuleCat.of R D) ≅
      ModuleCat.of R (HminusOne J M) :=
  (resolve J a he hs).isoLeftDerivedObj (tensorFun (R := R) M) 1 ≪≫
    ShortComplex.homologyMapIso (tensorHead J M) ≪≫ headIso J M

end
end GLCJet.Excess

/-! Naturality in the first argument of Mathlib Tor₁, on explicit cycles of the
chosen free resolution in the second argument. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.MonoidalCategory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R]

open TensorProduct
variable (J : Ideal R) {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

def viaHead (f : M →ₗ[R] N) : headSC J M ⟶ headSC J N :=
  (tensorHead J M).inv ≫
    (HomologicalComplex.shortComplexFunctor _ _ 1).map
      ((NatTrans.mapHomologicalComplex
        ((tensoringLeft (ModuleCat.{u} R)).map (ModuleCat.ofHom f)) _).app (freeComplex J)) ≫
    (tensorHead J N).hom

theorem viaHead_mid (f : M →ₗ[R] N) :
    (viaHead J f).τ₂ = ModuleCat.ofHom (f.rTensor (relations J)) := by
  simp only [viaHead,tensorHead, Iso.trans_inv, Iso.trans_hom, ShortComplex.comp_τ₂,
    ShortComplex.isoMk_hom_τ₂,Iso.refl_hom,Iso.refl_inv,
    Category.id_comp,Category.comp_id]
  rfl

theorem head_entry (z : M ⊗[R] relations J) (hz : down J M z = 0) :
    ((headSC J M).moduleCatCyclesIso.inv ≫ (headSC J M).homologyπ ≫ (headIso J M).hom)
      ⟨z,hz⟩ = cls (incoming J M) (down J M) z hz := by
  rw [headIso,Iso.trans_hom, ShortComplex.π_moduleCatCyclesIso_hom_assoc,
    Iso.inv_hom_id_assoc]
  exact Submodule.quotEquivOfEq_mk _ _ (range_eq J M) ⟨z,hz⟩

theorem head_natural (f : M →ₗ[R] N)
    (z : M ⊗[R] relations J) (hz : down J M z = 0)
    (w : N ⊗[R] relations J) (hw : down J N w = 0)
    (e : f.rTensor (relations J) z = w) :
    ((headIso J M).inv ≫ ShortComplex.homologyMap (viaHead J f) ≫ (headIso J N).hom)
        (cls (incoming J M) (down J M) z hz) = cls (incoming J N) (down J N) w hw := by
  let r := viaHead J f
  have hh : ((headSC J M).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap r ≫
      (headSC J N).moduleCatCyclesIso.hom) ⟨z,hz⟩ = ⟨w,hw⟩ := by
    apply Subtype.ext
    change (((headSC J M).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap r ≫
      (headSC J N).moduleCatCyclesIso.hom) ≫ ModuleCat.ofHom (LinearMap.ker (headSC J N).g.hom).subtype)
      (⟨z,hz⟩ : LinearMap.ker (headSC J M).g.hom) = w
    rw [Category.assoc,Category.assoc,ShortComplex.moduleCatCyclesIso_hom_subtype,
      ShortComplex.cyclesMap_i,ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc,viaHead_mid]
    exact e
  rw [← head_entry J z hz,← head_entry J w hw,← hh,← ModuleCat.comp_apply,← ModuleCat.comp_apply]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,ShortComplex.homologyπ_naturality_assoc,r]

variable {D : Type u} [AddCommGroup D] [Module R D] (a : R →ₗ[R] D)

abbrev move (D : Type u) [AddCommGroup D] [Module R D] (f : M →ₗ[R] N) :=
  ((Tor (ModuleCat.{u} R) 1).map (ModuleCat.ofHom f)).app (ModuleCat.of R D)

theorem tor_natural (he : Function.Exact (d₁ J) a) (hs : Function.Surjective a)
    (f : M →ₗ[R] N)
    (z : M ⊗[R] relations J) (hz : down J M z = 0)
    (w : N ⊗[R] relations J) (hw : down J N w = 0)
    (e : f.rTensor (relations J) z = w) :
    move (D := D) f ((torIso J M a he hs).inv (cls (incoming J M) (down J M) z hz)) =
      (torIso J N a he hs).inv (cls (incoming J N) (down J N) w hw) := by
  apply (ModuleCat.mono_iff_injective (torIso J N a he hs).hom).mp inferInstance
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← ModuleCat.comp_apply,Iso.inv_hom_id]
  change ((torIso J M a he hs).inv ≫
    (NatTrans.leftDerived ((tensoringLeft (ModuleCat.{u} R)).map (ModuleCat.ofHom f)) 1).app
      (ModuleCat.of R D) ≫ (torIso J N a he hs).hom) _ = _
  rw [ProjectiveResolution.leftDerived_app_eq _ (resolve J a he hs)]
  simp only [torIso,Iso.trans_inv,Iso.trans_hom,Category.assoc,Iso.inv_hom_id_assoc]
  have h := head_natural J f z hz w hw e
  rw [viaHead,ShortComplex.homologyMap_comp,ShortComplex.homologyMap_comp,Category.assoc] at h
  exact h

end
end GLCJet.Excess

/-! Scalars on Tor₁, acting through the first variable. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.MonoidalCategory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R]

open TensorProduct
variable {M N D : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup D] [Module R D]

abbrev TorOne (R : Type u) [CommRing R] (M D : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup D] [Module R D] :=
  ((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj (ModuleCat.of R D)

theorem move_add (f g : M →ₗ[R] N) :
    move D (f + g) = move D f + move D g := by
  let P := projectiveResolution (ModuleCat.of R D)
  let G := (tensoringLeft (ModuleCat.{u} R))
  have h : (NatTrans.mapHomologicalComplex (G.map (ModuleCat.ofHom (f + g))) _).app P.complex =
      (NatTrans.mapHomologicalComplex (G.map (ModuleCat.ofHom f)) _).app P.complex +
      (NatTrans.mapHomologicalComplex (G.map (ModuleCat.ofHom g)) _).app P.complex := by
    ext i : 1
    exact MonoidalPreadditive.add_whiskerRight (X := P.complex.X i)
      (ModuleCat.ofHom f) (ModuleCat.ofHom g)
  change (NatTrans.leftDerived (G.map (ModuleCat.ofHom (f + g))) 1).app (ModuleCat.of R D) =
    (NatTrans.leftDerived (G.map (ModuleCat.ofHom f)) 1).app (ModuleCat.of R D) +
    (NatTrans.leftDerived (G.map (ModuleCat.ofHom g)) 1).app (ModuleCat.of R D)
  rw [ProjectiveResolution.leftDerived_app_eq _ P,ProjectiveResolution.leftDerived_app_eq _ P,
    ProjectiveResolution.leftDerived_app_eq _ P,h,Functor.map_add,Preadditive.add_comp,
    Preadditive.comp_add]

theorem move_comp {A : Type u} [AddCommGroup A] [Module R A] (g : N →ₗ[R] A)
    (f : M →ₗ[R] N) : move D (g.comp f) = move D f ≫ move D g :=
  NatTrans.congr_app ((Tor (ModuleCat.{u} R) 1).map_comp
    (ModuleCat.ofHom f) (ModuleCat.ofHom g)) _

theorem move_id :
    move D (LinearMap.id : M →ₗ[R] M) = 𝟙 (TorOne R M D) :=
  NatTrans.congr_app ((Tor (ModuleCat.{u} R) 1).map_id (ModuleCat.of R M)) _

variable {A : Type u} [CommRing A]

def mult (φ : R →+* A) (b : A) :
    letI := Module.compHom A φ
    A →ₗ[R] A :=
  letI := Module.compHom A φ
  { toFun := (b * ·)
    map_add' := mul_add b
    map_smul' := fun a x => mul_left_comm b (φ a) x }

def scalar (φ : R →+* A) (D : Type u) [AddCommGroup D] [Module R D] :
    letI := Module.compHom A φ
    Module A (TorOne R A D) := by
  letI := Module.compHom A φ
  refine
    { smul := fun b z => move D (mult φ b) z
      smul_zero := fun _ => map_zero _
      smul_add := fun _ => map_add _
      one_smul := ?_
      mul_smul := ?_
      add_smul := ?_
      zero_smul := ?_ }
  · intro z
    change move D (mult φ 1) z = z
    rw [show mult φ 1 = LinearMap.id from LinearMap.ext (fun x => one_mul x),move_id]
    rfl
  · intro a b z
    change move D (mult φ (a*b)) z = move D (mult φ a) (move D (mult φ b) z)
    rw [show mult φ (a*b) = (mult φ a).comp (mult φ b) from
      LinearMap.ext (fun x => mul_assoc a b x),move_comp]
    rfl
  · intro a b z
    change move D (mult φ (a+b)) z = move D (mult φ a) z + move D (mult φ b) z
    rw [show mult φ (a+b) = mult φ a + mult φ b from
      LinearMap.ext (fun x => add_mul a b x),move_add]
    rfl
  · intro z
    have h := move_add (D := D) (mult φ 0) (mult φ 0)
    rw [show mult φ 0 + mult φ 0 = mult φ 0 by
          apply LinearMap.ext; intro x; change 0*x + 0*x = 0*x; simp] at h
    have e : move D (mult φ 0) = 0 := by exact add_left_cancel (by rw [add_zero]; exact h.symm)
    change move D (mult φ 0) z = 0
    rw [e];rfl

end
end GLCJet.Excess
