import GLCFirstQuadrantElimination

/-! The shifted mapping cone with no negative degrees. The source occupies
degree n and the target occupies degree n+1. -/
open CategoryTheory
noncomputable section
universe u
namespace GLCNonnegativeMappingCone
variable {R : Type u} [CommRing R]
variable {D E : CochainComplex (ModuleCat.{u} R) ℕ}

/-- Zero-padded target factors. -/
abbrev tailObj (E : CochainComplex (ModuleCat.{u} R) ℕ) : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R PUnit
  | n+1 => E.X n

def tailD (E : CochainComplex (ModuleCat.{u} R) ℕ) :
    (n : ℕ) → tailObj E n ⟶ E.X n
  | 0 => 0
  | n+1 => E.d n (n+1)

def object (D E : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (D.X n × tailObj E n)

def differential (f : D ⟶ E) (n : ℕ) : object D E n ⟶ object D E (n+1) :=
  ModuleCat.ofHom
    (((D.d n (n+1)).hom.comp (LinearMap.fst R (D.X n) (tailObj E n))).prod
      ((f.f n).hom.comp (LinearMap.fst R (D.X n) (tailObj E n)) -
        (tailD E n).hom.comp (LinearMap.snd R (D.X n) (tailObj E n))))

theorem differential_apply (f : D ⟶ E) (n : ℕ) (z : object D E n) :
    differential f n z = (D.d n (n+1) z.1, f.f n z.1 - tailD E n z.2) := rfl

theorem differential_square (f : D ⟶ E) (n : ℕ) :
    differential f n ≫ differential f (n+1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [ModuleCat.comp_apply, differential_apply, differential_apply]
  change (_, _) = (0, 0)
  congr 1
  · rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  · have hf := CategoryTheory.congr_fun (f.comm n (n+1)) z.1
    change E.d n (n+1) (f.f n z.1) = f.f (n+1) (D.d n (n+1) z.1) at hf
    change f.f (n+1) (D.d n (n+1) z.1) - E.d n (n+1) (f.f n z.1 - tailD E n z.2) = 0
    rw [map_sub, hf, sub_sub_cancel]
    cases n with
    | zero =>
      change E.d 0 1 ((0 : tailObj E 0 ⟶ E.X 0) z.2) = 0
      simp
    | succ n =>
      change E.d (n+1) (n+2) (E.d n (n+1) z.2) = 0
      rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
      rfl

def cone (f : D ⟶ E) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (object D E) (differential f) (differential_square f)

theorem cone_read (f : D ⟶ E) (n : ℕ) : (cone f).d n (n+1) = differential f n :=
  CochainComplex.of_d _ _ _ n


open GLCAmitsurAugmentation

theorem cclosed (f : D ⟶ E) (n : ℕ) (z : object D E n)
    (hz : (cone f).d n (n+1) z = 0) :
    D.d n (n+1) z.1 = 0 ∧ f.f n z.1 = tailD E n z.2 := by
  rw [cone_read] at hz
  have hz := (differential_apply f n z).symm.trans hz
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  exact ⟨h₁, sub_eq_zero.mp h₂⟩

theorem cycle_image_zero (f : D ⟶ E) [QuasiIso f] (n : ℕ)
    (x : D.X n) (hx : D.d n (n+1) x = 0) (hfx : E.d n (n+1) (f.f n x) = 0)
    (hy : cycleClass E n (f.f n x) hfx = 0) :
    cycleClass D n x hx = 0 := by
  obtain ⟨_,hm⟩ := cycleClass_map D E f n x hx
  haveI : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).mp inferInstance
  apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap f n)).mp inferInstance
  rw [hm, hy, map_zero]

theorem lift_cycle_class (f : D ⟶ E) [QuasiIso f] (n : ℕ)
    (x : E.X n) (hx : E.d n (n+1) x = 0) :
    ∃ v : D.X n, ∃ hv : D.d n (n+1) v = 0,
      cycleClass E n (f.f n v) (by rw [apply_comp_eq_comp (f.comm n (n+1)), hv, map_zero]) =
        cycleClass E n x hx := by
  haveI : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).mp inferInstance
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap f n)).mp
    inferInstance (cycleClass E n x hx)
  obtain ⟨v,hv,rfl⟩ := cycleClass_lift D n c
  obtain ⟨_,hm⟩ := cycleClass_map D E f n v hv
  exact ⟨v,hv,hm.symm.trans hc⟩

theorem zero_closed_of_quasiIso (f : D ⟶ E) [QuasiIso f] (z : object D E 0)
    (hz : (cone f).d 0 1 z = 0) : z = 0 := by
  obtain ⟨hx,hy⟩ := cclosed f 0 z hz
  have hm : f.f 0 z.1 = 0 := by simpa [tailD] using hy
  have hcy : E.d 0 1 (f.f 0 z.1) = 0 := by rw [hm, map_zero]
  have hzero : cycleClass E 0 (f.f 0 z.1) hcy = 0 :=
    (cycleClass_zero_iff E 0 _ hcy).mpr ⟨0, by rw [map_zero,hm]⟩
  have hpre := (cycleClass_zero_iff D 0 z.1 hx).mp
    (cycle_image_zero f 0 z.1 hx hcy hzero)
  rw [prev_zero] at hpre
  obtain ⟨v,hv⟩ := hpre
  rw [D.shape 0 0 (by decide)] at hv
  exact Prod.ext hv.symm (Subsingleton.elim _ _)

theorem primitive_of_quasiIso (f : D ⟶ E) [QuasiIso f] (n : ℕ) (z : object D E (n+1))
    (hz : (cone f).d (n+1) (n+2) z = 0) :
    ∃ w : object D E n, (cone f).d n (n+1) w = z := by
  obtain ⟨hx,hy⟩ := cclosed f (n+1) z hz
  change f.f (n+1) z.1 = E.d n (n+1) z.2 at hy
  have hcy : E.d (n+1) (n+2) (f.f (n+1) z.1) = 0 := by
    rw [hy, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  have hzero : cycleClass E (n+1) (f.f (n+1) z.1) hcy = 0 := by
    apply (cycleClass_zero_iff E (n+1) _ hcy).mpr
    rw [prev_succ]
    exact ⟨z.2,hy.symm⟩
  have hpre := (cycleClass_zero_iff D (n+1) z.1 hx).mp
    (cycle_image_zero f (n+1) z.1 hx hcy hzero)
  rw [prev_succ] at hpre
  obtain ⟨u,hu⟩ := hpre
  have hc : E.d n (n+1) (z.2 - f.f n u) = 0 := by
    rw [map_sub, apply_comp_eq_comp (f.comm n (n+1)), hu, hy, sub_self]
  obtain ⟨v,hv,hclass⟩ := lift_cycle_class f n (z.2 - f.f n u) hc
  have hv' : E.d n (n+1) (f.f n v) = 0 := by
    rw [apply_comp_eq_comp (f.comm n (n+1)),hv,map_zero]
  have hcy' : E.d n (n+1) (z.2 - f.f n u - f.f n v) = 0 := by rw [map_sub,hc,hv',sub_zero]
  have hres : cycleClass E n _ hcy' = 0 := by
    rw [GLCFirstQuadrantElimination.cycleClass_sub E n _ _ hc hv', hclass, sub_self]
  have hw := (cycleClass_zero_iff E n _ hcy').mp hres
  have hd : D.d n (n+1) (u+v) = z.1 := by rw [map_add,hu,hv,add_zero]
  cases n with
  | zero =>
    rw [prev_zero] at hw
    obtain ⟨b,hb⟩ := hw
    rw [E.shape 0 0 (by decide)] at hb
    refine ⟨(u+v, default), ?_⟩
    rw [cone_read]
    refine (differential_apply f _ _).trans ?_
    apply Prod.ext hd
    change f.f 0 (u+v) - (0 : tailObj E 0 ⟶ E.X 0) default = z.2
    change 0 = _ at hb
    rw [map_add]
    change f.f 0 u + f.f 0 v - (0 : E.X 0) = z.2
    rw [sub_zero]
    rw [← sub_add_eq_sub_sub] at hb
    exact (sub_eq_zero.mp hb.symm).symm
  | succ n =>
    rw [prev_succ] at hw
    obtain ⟨b,hb⟩ := hw
    refine ⟨(u+v,-b),?_⟩
    rw [cone_read]
    refine (differential_apply f _ _).trans ?_
    apply Prod.ext hd
    change f.f (n+1) (u+v) - E.d n (n+1) (-b) = z.2
    rw [map_add,map_neg,hb]
    abel

/-- The nonnegative shifted cone is acyclic when the underlying map is a quasi-isomorphism. -/
theorem cone_exact_of_quasiIso (f : D ⟶ E) [QuasiIso f] (n : ℕ) : (cone f).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ ((ComplexShape.up ℕ).prev n) n (n+1) rfl (next_eq n),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((cone f).d ((ComplexShape.up ℕ).prev n) n) ((cone f).d n (n+1))
  intro z
  constructor
  · intro hz
    cases n with
    | zero => exact ⟨0, by rw [map_zero,zero_closed_of_quasiIso f z hz]⟩
    | succ n =>
      rw [prev_succ]
      exact primitive_of_quasiIso f n z hz
  · rintro ⟨b,rfl⟩
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl


theorem tail_boundary_iff (n : ℕ) (x : E.X n) (hx : E.d n (n+1) x = 0) :
    cycleClass E n x hx = 0 ↔ ∃ a : tailObj E n, tailD E n a = x := by
  rw [cycleClass_zero_iff]
  cases n with
  | zero =>
    rw [prev_zero,E.shape 0 0 (by decide)]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨default,hv⟩
    · rintro ⟨v,hv⟩
      exact ⟨0,hv⟩
  | succ n =>
    rw [prev_succ]
    rfl

theorem cone_primitive (f : D ⟶ E) (n : ℕ) (hex : (cone f).ExactAt n)
    (z : object D E n) (hz : (cone f).d n (n+1) z = 0) :
    ∃ w : (cone f).X ((ComplexShape.up ℕ).prev n),
      (cone f).d ((ComplexShape.up ℕ).prev n) n w = z := by
  rw [HomologicalComplex.exactAt_iff' _ ((ComplexShape.up ℕ).prev n) n (n+1) rfl (next_eq n),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hex
  exact (hex z).mp hz

theorem homology_surj_of_cone_exact (f : D ⟶ E) (hex : ∀ n, (cone f).ExactAt n) (n : ℕ) :
    Function.Surjective (HomologicalComplex.homologyMap f n) := by
  intro a
  obtain ⟨y,hy,rfl⟩ := cycleClass_lift E n a
  let z : object D E (n+1) := (0,y)
  have hz : (cone f).d (n+1) (n+2) z = 0 := by
    rw [cone_read]
    refine (differential_apply f _ _).trans ?_
    change (D.d (n+1) (n+2) 0, f.f (n+1) 0 - E.d n (n+1) y) = (0,0)
    rw [map_zero,map_zero,hy,sub_zero]
  have hp := cone_primitive f (n+1) (hex _) z hz
  rw [prev_succ] at hp
  obtain ⟨w,hw⟩ := hp
  rw [cone_read] at hw
  have hw := (differential_apply f n w).symm.trans hw
  have hw₁ : D.d n (n+1) w.1 = 0 := congrArg Prod.fst hw
  have hw₂ : f.f n w.1 - tailD E n w.2 = y := congrArg Prod.snd hw
  obtain ⟨hfx,hm⟩ := cycleClass_map D E f n w.1 hw₁
  have ht : E.d n (n+1) (tailD E n w.2) = 0 := by
    have e := (sub_eq_iff_eq_add.mp hw₂)
    have ht : tailD E n w.2 = f.f n w.1 - y := (eq_sub_of_add_eq' e.symm)
    rw [ht,map_sub,hfx,hy,sub_zero]
  refine ⟨cycleClass D n w.1 hw₁, ?_⟩
  rw [hm]
  have he : cycleClass E n y hy = cycleClass E n (f.f n w.1 - tailD E n w.2) (by rw [map_sub,hfx,ht,sub_zero]) := by
    congr 1
    exact hw₂.symm
  rw [he,GLCFirstQuadrantElimination.cycleClass_sub E n _ _ hfx ht,
    (tail_boundary_iff n _ ht).mpr ⟨w.2,rfl⟩,sub_zero]

theorem homology_inj_of_cone_exact (f : D ⟶ E) (hex : ∀ n, (cone f).ExactAt n) (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap f n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x,hx,rfl⟩ := cycleClass_lift D n a
  obtain ⟨hfx,hm⟩ := cycleClass_map D E f n x hx
  obtain ⟨y,hy⟩ := (tail_boundary_iff n _ hfx).mp (hm.symm.trans ha)
  let z : object D E n := (x,y)
  have hz : (cone f).d n (n+1) z = 0 := by
    rw [cone_read]
    refine (differential_apply f _ _).trans ?_
    change (D.d n (n+1) x, f.f n x - tailD E n y) = (0,0)
    rw [hx,hy,sub_self]
  have hp := cone_primitive f n (hex n) z hz
  apply (cycleClass_zero_iff D n x hx).mpr
  cases n with
  | zero =>
    rw [prev_zero] at hp ⊢
    obtain ⟨v,hv⟩ := hp
    rw [(cone f).shape 0 0 (by decide)] at hv
    have hz' : (0 : object D E 0) = z := hv
    have hh : (0 : D.X 0) = x := congrArg Prod.fst hz'
    exact ⟨0,by rw [map_zero,hh]⟩
  | succ n =>
    rw [prev_succ] at hp ⊢
    obtain ⟨v,hv⟩ := hp
    rw [cone_read] at hv
    exact ⟨v.1, congrArg Prod.fst ((differential_apply f n v).symm.trans hv)⟩

/-- Exactness of the nonnegative shifted cone detects quasi-isomorphisms. -/
theorem quasiIso_iff_cone_exact (f : D ⟶ E) : QuasiIso f ↔ ∀ n, (cone f).ExactAt n := by
  refine ⟨fun hf n => @cone_exact_of_quasiIso _ _ _ _ f hf n, ?_⟩
  intro h
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI := (ModuleCat.mono_iff_injective _).mpr (homology_inj_of_cone_exact f h n)
  haveI := (ModuleCat.epi_iff_surjective _).mpr (homology_surj_of_cone_exact f h n)
  exact isIso_of_mono_of_epi _


section Maps
variable {D' E' D'' E'' : CochainComplex (ModuleCat.{u} R) ℕ}

def tailMap (b : E ⟶ E') : (n : ℕ) → tailObj E n ⟶ tailObj E' n
  | 0 => 0
  | n+1 => b.f n

theorem tailMap_comm (b : E ⟶ E') (n : ℕ) :
    tailMap b n ≫ tailD E' n = tailD E n ≫ b.f n := by
  cases n with
  | zero => simp [tailD,tailMap]
  | succ n => exact b.comm n (n+1)

def coneMapF (a : D ⟶ D') (b : E ⟶ E') (n : ℕ) : object D E n ⟶ object D' E' n :=
  ModuleCat.ofHom (((a.f n).hom.comp (LinearMap.fst _ _ _)).prod
    ((tailMap b n).hom.comp (LinearMap.snd _ _ _)))

theorem coneMapF_apply (a : D ⟶ D') (b : E ⟶ E') (n : ℕ) (z : object D E n) :
    coneMapF a b n z = (a.f n z.1, tailMap b n z.2) := rfl

/-- The actual chain map of nonnegative cones induced by a commuting square. -/
def coneMap {f : D ⟶ E} {g : D' ⟶ E'} (a : D ⟶ D') (b : E ⟶ E') (h : f ≫ b = a ≫ g) :
    cone f ⟶ cone g where
  f n := coneMapF a b n
  comm' n m nm := by
    change n+1=m at nm
    subst m
    rw [cone_read,cone_read]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change differential g n (coneMapF a b n z) = coneMapF a b (n+1) (differential f n z)
    rw [differential_apply,differential_apply,coneMapF_apply]
    have h1 : D'.d n (n+1) (a.f n z.1) = a.f (n+1) (D.d n (n+1) z.1) :=
      CategoryTheory.congr_fun (a.comm n (n+1)) z.1
    apply Prod.ext h1
    have hb : tailD E' n (tailMap b n z.2) = b.f n (tailD E n z.2) :=
      CategoryTheory.congr_fun (tailMap_comm b n) z.2
    have hh : b.f n (f.f n z.1) = g.f n (a.f n z.1) :=
      CategoryTheory.congr_fun (HomologicalComplex.congr_hom h n) z.1
    change g.f n (a.f n z.1) - tailD E' n (tailMap b n z.2) =
      b.f n (f.f n z.1 - tailD E n z.2)
    rw [map_sub,hb,hh]

theorem coneMap_zero {f : D ⟶ E} {g : D' ⟶ E'} :
    coneMap (0 : D ⟶ D') (0 : E ⟶ E') (by simp : f ≫ 0 = 0 ≫ g) = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (0, tailMap (0 : E ⟶ E') n z.2) = (0,0)
  cases n <;> rfl

theorem coneMap_comp {f : D ⟶ E} {g : D' ⟶ E'} {k : D'' ⟶ E''}
    (a : D ⟶ D') (b : E ⟶ E') (a' : D' ⟶ D'') (b' : E' ⟶ E'')
    (h : f ≫ b = a ≫ g) (h' : g ≫ b' = a' ≫ k) :
    coneMap a b h ≫ coneMap a' b' h' =
      coneMap (a ≫ a') (b ≫ b') (by rw [← Category.assoc,h,Category.assoc,h',Category.assoc]) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change coneMapF a' b' n (coneMapF a b n z) = coneMapF (a ≫ a') (b ≫ b') n z
  rw [coneMapF_apply,coneMapF_apply,coneMapF_apply]
  apply Prod.ext
  · rfl
  · cases n <;> rfl

end Maps
end GLCNonnegativeMappingCone
