import GLCFirstQuadrantVerticalElimination

open CategoryTheory CategoryTheory.Limits
open GLCAmitsurAugmentation GLCFirstQuadrantCoordinates GLCFirstQuadrantElimination
open GLCFirstQuadrantVerticalElimination
noncomputable section
universe u
namespace GLCFirstQuadrantBottom
set_option autoImplicit false
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

/-- A compatible cochain complex of kernels in vertical degree zero. -/
structure Bottom (D : CochainComplex (ModuleCat.{u} A) ℕ) where
  ι (n : ℕ) : D.X n ⟶ (K.X n).X 0
  closed (n : ℕ) : ι n ≫ (K.X n).d 0 1 = 0
  universal (n : ℕ) : IsLimit (KernelFork.ofι (ι n) (closed n))
  comm (n : ℕ) : ι n ≫ (K.d n (n+1)).f 0 = D.d n (n+1) ≫ ι (n+1)

variable {K} {D : CochainComplex (ModuleCat.{u} A) ℕ} (B : Bottom K D)

def bottomMap : D ⟶ (T) where
  f n := B.ι n ≫ K.ιTotal up n 0 n rfl
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [Category.assoc, differential_from, Preadditive.comp_add, Units.smul_def, Preadditive.comp_zsmul,
      ← Category.assoc, B.comm, Category.assoc]
    simp [← Category.assoc, B.closed]

theorem bottomMap_apply (n : ℕ) (x : D.X n) :
    (bottomMap B).f n x = K.ιTotal up n 0 n rfl (B.ι n x) := rfl

theorem lift_of_closed (n : ℕ) (x : (K.X n).X 0) (hx : (K.X n).d 0 1 x = 0) :
    ∃ y : D.X n, B.ι n y = x := by
  let g := (B.universal n).lift (ModuleCat.kernelCone ((K.X n).d 0 1))
  refine ⟨g ⟨x,hx⟩, ?_⟩
  have hg := (B.universal n).fac (ModuleCat.kernelCone ((K.X n).d 0 1)) WalkingParallelPair.zero
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) ⟨x,hx⟩

theorem iota_injective (n : ℕ) : Function.Injective (B.ι n) := by
  letI : Mono (B.ι n) := mono_of_isLimit_fork (B.universal n)
  exact (ModuleCat.mono_iff_injective (B.ι n)).mp inferInstance

theorem bottomMap_below (n : ℕ) (x : D.X n) :
    BelowZero K n n ((bottomMap B).f n x) := by
  intro i j e hi
  rw [bottomMap_apply, project_other_insertion K n 0 i j n rfl e (by omega)]

theorem bottomMap_inj (n : ℕ) : Function.Injective ((bottomMap B).f n) := by
  intro x y h
  rw [bottomMap_apply, bottomMap_apply] at h
  apply iota_injective B n
  simpa only [project_insertion] using congrArg (fun x => project K n 0 n rfl x) h


theorem lift_bottom (n : ℕ) (z : (T).X n) (hz : BelowZero K n n z)
    (hd : BelowZero K (n+1) (n+1) ((T).d n (n+1) z)) :
    ∃ x : D.X n, (bottomMap B).f n x = z := by
  obtain ⟨x,hx⟩ := lift_of_closed B n _ (leading_closed K n 0 n rfl z hz hd)
  refine ⟨x,?_⟩
  rw [bottomMap_apply, hx, bottom_representation K n z hz]

variable (hex : ∀ p q : ℕ, (K.X p).ExactAt (q+1))
include hex

theorem bottomMap_homology_surjective (n : ℕ) :
    Function.Surjective (HomologicalComplex.homologyMap (bottomMap B) n) := by
  intro y
  obtain ⟨z,hz,rfl⟩ := cycleClass_lift (T) n y
  have hred : ∃ w : (T).X ((up).prev n),
      BelowZero K n n (z - (T).d ((up).prev n) n w) := by
    cases n with
    | zero =>
      exact ⟨0, fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n =>
      rw [prev_succ]
      exact erase_through K hex n (n+1) le_rfl z (by rw [hz]; exact below_zero _ _ _)
  obtain ⟨w,hw⟩ := hred
  have hb : (T).d n (n+1) ((T).d ((up).prev n) n w) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]; simp
  have hzw := show (T).d n (n+1) (z-(T).d ((up).prev n) n w) = 0 by
    rw [map_sub,hz,hb,sub_zero]
  obtain ⟨x,hx⟩ := lift_bottom B n _ hw (by rw [hzw]; exact below_zero _ _ _)
  have hxc : D.d n (n+1) x = 0 := by
    apply bottomMap_inj B (n+1)
    rw [← apply_comp_eq_comp ((bottomMap B).comm n (n+1)), hx, hzw, map_zero]
  refine ⟨cycleClass D n x hxc, ?_⟩
  obtain ⟨hu,hu'⟩ := cycleClass_map D (T) (bottomMap B) n x hxc
  rw [hu']
  have equ : cycleClass (T) n _ hu = cycleClass (T) n _ hzw := by
    congr 1
  rw [equ, cycleClass_sub (T) n z _ hz hb,
    (cycleClass_zero_iff (T) n _ hb).mpr ⟨w,rfl⟩, sub_zero]

theorem bottomMap_homology_injective (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (bottomMap B) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨x,hxc,rfl⟩ := cycleClass_lift D n x
  obtain ⟨hu,hu'⟩ := cycleClass_map D (T) (bottomMap B) n x hxc
  rw [hu'] at hx
  have hbound := (cycleClass_zero_iff (T) n _ hu).mp hx
  apply (cycleClass_zero_iff D n x hxc).mpr
  cases n with
  | zero =>
    rw [prev_zero] at hbound ⊢
    obtain ⟨w,hw⟩ := hbound
    have hzero : (bottomMap B).f 0 x = 0 := by
      rw [HomologicalComplex.shape _ _ _ (by decide)] at hw
      exact hw.symm
    have : x = 0 := (bottomMap_inj B 0) (by rw [hzero, map_zero])
    exact ⟨0, by simp [this]⟩
  | succ n =>
    rw [prev_succ] at hbound ⊢
    obtain ⟨w,hw⟩ := hbound
    have hd : BelowZero K (n+1) (n+1) ((T).d n (n+1) w) := by
      rw [hw]
      exact bottomMap_below B (n+1) x
    have hred : ∃ u : (T).X ((up).prev n),
        BelowZero K n n (w - (T).d ((up).prev n) n u) := by
      cases n with
      | zero =>
        exact ⟨0, fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
      | succ n =>
        rw [prev_succ]
        exact erase_through K hex n (n+1) le_rfl w (below_mono K hd (by omega))
    obtain ⟨u,hu⟩ := hred
    have he : (T).d n (n+1) (w - (T).d ((up).prev n) n u) = (bottomMap B).f (n+1) x := by
      rw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d, hw]; simp
    obtain ⟨v,hv⟩ := lift_bottom B n _ hu (by rw [he]; exact bottomMap_below B (n+1) x)
    refine ⟨v, (bottomMap_inj B (n+1)) ?_⟩
    rw [← apply_comp_eq_comp ((bottomMap B).comm n (n+1)), hv, he]

/-- The actual bottom kernel complex computes total cohomology when the
columns have no higher vertical cohomology. -/
theorem bottomMap_quasiIso : QuasiIso (bottomMap B) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI := (ModuleCat.mono_iff_injective _).mpr (bottomMap_homology_injective B hex n)
  haveI := (ModuleCat.epi_iff_surjective _).mpr (bottomMap_homology_surjective B hex n)
  exact isIso_of_mono_of_epi _

end GLCFirstQuadrantBottom
