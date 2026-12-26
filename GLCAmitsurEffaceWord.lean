import GLCAmitsurEffaceStep

/-! A relative cocycle criterion for an injective comparison of module complexes. -/
open CategoryTheory HomologicalComplex
namespace GLCAmitsurEfface
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
variable {A : Type u} [CommRing A] {K L : CochainComplex (ModuleCat.{u} A) ℤ}

def Lifts (f : K ⟶ L) : Prop :=
  ∀ (i : ℤ) (x : L.X (i+1)) (a : K.X (i+1+1)),
    L.d (i+1) (i+1+1) x = f.f (i+1+1) a →
    ∃ (b : K.X (i+1)) (y : L.X i), x = f.f (i+1) b + L.d i (i+1) y

theorem detect_boundary (K : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ)
    (z : K.cycles (i+1)) :
    K.homologyπ (i+1) z = 0 ↔ ∃ y : K.X i, K.d i (i+1) y = K.iCycles (i+1) z := by
  let S := ShortComplex.mk _ _ (K.toCycles_comp_homologyπ i (i+1))
  have e : S.Exact := S.exact_of_g_is_cokernel
    (K.homologyIsCokernel _ _ (ComplexShape.prev_eq' _ (by rfl)))
  have t (y : K.X i) : K.iCycles (i+1) (K.toCycles i (i+1) y) = K.d i (i+1) y :=
    ConcreteCategory.congr_hom (K.toCycles_i _ _) y
  constructor
  · intro h
    obtain ⟨y,hy⟩ := S.moduleCat_exact_iff.mp e z h
    exact ⟨y,(t y).symm.trans (congrArg (K.iCycles (i+1)) hy)⟩
  · rintro ⟨y,hy⟩
    have he : K.toCycles i (i+1) y = z :=
      (ModuleCat.mono_iff_injective _).mp inferInstance ((t y).trans hy)
    rw [← he]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i+1)) y

theorem lifts_boundary (f : K ⟶ L) (h : Lifts f)
    (injF : ∀ i, Function.Injective (f.f i)) (i : ℤ)
    (y : L.X i) (a : K.X (i+1)) (e : L.d i (i+1) y = f.f (i+1) a) :
    ∃ b : K.X i, K.d i (i+1) b = a := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  obtain ⟨b,z,hz⟩ := h j y a e
  refine ⟨b,injF _ ?_⟩
  rw [← e,hz,map_add,← ModuleCat.comp_apply, ← f.comm,ModuleCat.comp_apply,
    ← ModuleCat.comp_apply (L.d _ _) (L.d _ _),d_comp_d]
  exact (add_zero _).symm

theorem lifts_cycles (f : K ⟶ L) (h : Lifts f)
    (injF : ∀ i, Function.Injective (f.f i)) (i : ℤ) (x : L.cycles (i+1)) :
    ∃ b : K.cycles (i+1), L.homologyπ (i+1) (cyclesMap f (i+1) b) =
      L.homologyπ (i+1) x := by
  let j := i+1
  obtain ⟨b,y,e⟩ := h i (L.iCycles j x) 0 (by
    rw [map_zero]; exact ConcreteCategory.congr_hom (L.iCycles_d _ _) x)
  have t : K.d j (j+1) b = 0 := by
    apply injF (j+1)
    rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply]
    have hz : L.d j (j+1) (L.iCycles j x) = 0 :=
      ConcreteCategory.congr_hom (L.iCycles_d _ _) x
    rw [e,map_add, ← ModuleCat.comp_apply (L.d i _) _,d_comp_d] at hz
    exact (add_zero _).symm.trans hz
  let S := ShortComplex.mk _ _ (K.iCycles_d j (j+1))
  have ex : S.Exact := S.exact_of_f_is_kernel
    (K.cyclesIsKernel _ _ (ComplexShape.next_eq' _ (by rfl)))
  obtain ⟨c,hc⟩ := S.moduleCat_exact_iff.mp ex b t
  change K.iCycles j c = b at hc
  refine ⟨c,Eq.symm (sub_eq_zero.mp ?_)⟩
  rw [← map_sub,detect_boundary]
  refine ⟨y,?_⟩
  change L.d i j y = L.iCycles j (x - cyclesMap f j c)
  rw [map_sub, ← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,hc,e,add_sub_cancel_left]

theorem compare (f : K ⟶ L) (h : Lifts f)
    (injF : ∀ i, Function.Injective (f.f i)) : QuasiIso f := by
  constructor
  intro j
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let j := i+1
  have hinj : ∀ z : K.homology j, homologyMap f j z = 0 → z = 0 := by
    intro z hz
    obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).mp inferInstance z
    rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply] at hz
    obtain ⟨y,hy⟩ := (detect_boundary L i _).mp hz
    rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply] at hy
    exact (detect_boundary K i x).mpr (lifts_boundary f h injF i y _ hy)
  haveI : Mono (homologyMap f j) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro a b e
    exact sub_eq_zero.mp (hinj _ (by rw [map_sub,e,sub_self]))
  haveI : Epi (homologyMap f j) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ j)).mp inferInstance z
    obtain ⟨b,hb⟩ := lifts_cycles f h injF i x
    refine ⟨K.homologyπ j b,?_⟩
    rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply]
    exact hb
  exact isIso_of_mono_of_epi _

end
end GLCAmitsurEfface
