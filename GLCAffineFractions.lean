import GLCAffineReuse
import GLCSchemeModulePullback
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import GLCAffineTildeUnit
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Category.ModuleCat.Kernels
import GLCAffineCartierNumerators
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-! Recognition of affine associated sheaves by local fractions of actual
global sections. No finite generation, chosen generators or given
presentation are required. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeFromGlobal GLCAffineTildeHomEquiv
open GLCAffineTildeHomUnique GLCAffineReuse GLCAffineTildeFunctor

namespace GLCAffineFractions
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
set_option maxRecDepth 400

variable {R : Type u} [CommRing R]
local notation "O" => Opens (PrimeSpectrum.Top R)
local notation "D" => PrimeSpectrum.basicOpen

/-- Elementwise localization at each point. Sections are locally fractions
of global sections, and a global section vanishing near a point is killed
by some scalar outside its prime. -/
structure Fractions (F : (Spec (CommRingCat.of R)).Modules) : Prop where
  lift : ∀ (U : O) (s : F.val.obj (op U)) (x : U),
    ∃ (V : O) (_ : x.val ∈ V) (i : V ⟶ U) (m : Global F) (d : R),
      V ≤ D d ∧ localNumerator (G := F) (𝟙 (Global F)) V m =
        StructureSheaf.toOpen R V d • F.val.map i.op s
  kill : ∀ (U : O) (m : Global F) (x : U),
    localNumerator (G := F) (𝟙 (Global F)) U m = 0 →
      ∃ d ∈ x.val.asIdeal.primeCompl, d • m = 0

/-- Only a neighbourhood basis of principal opens needs to pass the test. -/
def LocalizingBasis (F : (Spec (CommRingCat.of R)).Modules) : Prop :=
  ∀ (U : O) (x : U), ∃ r : R, x.val ∈ D r ∧ D r ≤ U ∧
    IsLocalizedModule (Submonoid.powers r) (restrictOn F (homOfLE (le_top : D r ≤ ⊤)))

variable (F : (Spec (CommRingCat.of R)).Modules)

theorem of_basis (h : LocalizingBasis F) : Fractions F where
  lift U s x := by
    obtain ⟨r, hx, hr, hl⟩ := h U x
    let i := homOfLE hr
    obtain ⟨⟨m, t⟩, e⟩ := IsLocalizedModule.surj (Submonoid.powers r)
      (restrictOn F (homOfLE (le_top : D r ≤ ⊤))) (F.val.map i.op s)
    refine ⟨D r, hx, i, m, t, ?_, e.symm⟩
    intro p hp
    obtain ⟨n, hn⟩ := t.property
    exact hn ▸ pow_mem (show r ∈ p.asIdeal.primeCompl from hp) n
  kill U m x hm := by
    obtain ⟨r, hx, hr, hl⟩ := h U x
    have z : restrictOn F (homOfLE (le_top : D r ≤ ⊤)) m =
        restrictOn F (homOfLE (le_top : D r ≤ ⊤)) 0 := by
      rw [map_zero]
      change localNumerator (G := F) (𝟙 (Global F)) (D r) m = 0
      rw [← localNumerator_res (G := F) _ (homOfLE hr), hm, map_zero]
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers r) _).mp z
    obtain ⟨n, hn⟩ := t.property
    exact ⟨t, hn ▸ pow_mem (show r ∈ x.val.asIdeal.primeCompl from hx) n,
      ht.trans (smul_zero _)⟩

theorem of_basicOpen (h : ∀ r : R, IsLocalizedModule (Submonoid.powers r)
    (restrictOn F (homOfLE (le_top : D r ≤ ⊤)))) : Fractions F := by
  apply of_basis
  intro U x
  obtain ⟨_, ⟨g, rfl⟩, hg, hU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen x.val x.property
  exact ⟨g, hg, hU, h g⟩

private theorem eval_res {U V : O} (i : V ⟶ U) (s : (tilde (Global F)).val.obj (op U)) :
    (evalGlobal F).val.app (op V) ((tilde (Global F)).val.map i.op s) =
      F.val.map i.op ((evalGlobal F).val.app (op U) s) :=
  congrArg (fun k => k s) ((evalGlobal F).val.naturality i.op)

private theorem fraction_iff (U : O) (m : Global F) (d : R) (hd : U ≤ D d)
    (s : F.val.obj (op U)) :
    (evalGlobal F).val.app (op U) (Tilde.const (Global F) m d U (fun _ h => hd h)) = s ↔
      localNumerator (G := F) (𝟙 (Global F)) U m = StructureSheaf.toOpen R U d • s := by
  change (fromGlobal (G := F) (𝟙 (Global F))).val.app (op U) _ = s ↔ _
  rw [fromGlobal_fraction (G := F) _ U m d hd, quotient_eq_iff]

theorem injective (h : Fractions F) (U : O) :
    Function.Injective ((evalGlobal F).val.app (op U)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  apply Subtype.ext
  funext x
  obtain ⟨V,hx,i,m,d,hd,he⟩ := Tilde.exists_const (Global F) U s x.val x.property
  have z := eval_res F i s
  rw [hs, map_zero] at z
  have hz := (fraction_iff F V m d (fun p hp => hd p hp) 0).mp (he ▸ z)
  rw [smul_zero] at hz
  obtain ⟨t, ht, hm⟩ := h.kill V m ⟨x.val,hx⟩ hz
  have v : s.val x = LocalizedModule.mk m (⟨d, hd _ hx⟩ : x.val.asIdeal.primeCompl) :=
    congrFun (Subtype.ext_iff.mp he.symm) ⟨x.val,hx⟩
  change s.val x = 0
  rw [v]
  apply LocalizedModule.eq_zero_of_smul_eq_zero t ht
  rw [LocalizedModule.smul'_mk, hm]
  simp

theorem surjective (h : Fractions F) (U : O) :
    Function.Surjective ((evalGlobal F).val.app (op U)) := by
  classical
  intro s
  choose V hx i m d hd hs using h.lift U s
  let t (x : U) := Tilde.const (Global F) (m x) (d x) (V x) (fun _ k => hd x k)
  have ht (x : U) : (evalGlobal F).val.app (op (V x)) (t x) = F.val.map (i x).op s :=
    (fraction_iff F (V x) (m x) (d x) (hd x) _).mpr (hs x)
  let H := (SheafOfModules.toSheaf _).obj (tilde (Global F))
  have hc : TopCat.Presheaf.IsCompatible H.val V t := by
    intro x y
    let l := Opens.infLELeft (V x) (V y)
    let r := Opens.infLERight (V x) (V y)
    apply injective F h (V x ⊓ V y)
    change (evalGlobal F).val.app _ ((tilde (Global F)).val.map l.op (t x)) =
      (evalGlobal F).val.app _ ((tilde (Global F)).val.map r.op (t y))
    rw [eval_res, eval_res, ht, ht]
    change F.val.presheaf.map l.op (F.val.presheaf.map (i x).op s) =
      F.val.presheaf.map r.op (F.val.presheaf.map (i y).op s)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.val.presheaf.map_comp, ← F.val.presheaf.map_comp]
    rfl
  have cover : U ≤ iSup V := fun p hp => Opens.mem_iSup.mpr ⟨⟨p,hp⟩,hx ⟨p,hp⟩⟩
  obtain ⟨y,hy,_⟩ := TopCat.Sheaf.existsUnique_gluing' H V U i cover t hc
  refine ⟨y, TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj F)
    V U i cover _ _ (fun x => ?_)⟩
  exact (eval_res F (i x) y).symm.trans ((congrArg ((evalGlobal F).val.app (op (V x)))
    (hy x)).trans (ht x))

/-- The canonical presentation. The forward morphism is evaluation. -/
def presentation (h : Fractions F) : tilde (Global F) ≅ F :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => (LinearEquiv.ofBijective
      ((evalGlobal F).val.app U).hom ⟨injective F h U.unop, surjective F h U.unop⟩).toModuleIso)
      (fun _ _ i => (evalGlobal F).val.naturality i))

theorem presentation_hom (h : Fractions F) : (presentation F h).hom = evalGlobal F := rfl

theorem natural {G : (Spec (CommRingCat.of R)).Modules} (h : Fractions F) (k : Fractions G) (f : F ⟶ G) :
    (tildeFunctor R).map (globalMap f) ≫ (presentation G k).hom =
      (presentation F h).hom ≫ f :=
  evalGlobal_naturality f

private theorem of_eval (h : IsIso (evalGlobal F)) : Fractions F where
  lift U s x := by
    let a := isoOn (asIso (evalGlobal F)) U
    obtain ⟨V,hx,i,m,d,hd,he⟩ := Tilde.exists_const (Global F) U (a.symm s) x.val x.property
    refine ⟨V, hx, i, m, d, fun p hp => hd p hp, (fraction_iff F V m d (fun p hp => hd p hp) _).mp ?_⟩
    have eq : (evalGlobal F).val.app (op U) (a.symm s) = s := a.apply_symm_apply s
    exact (congrArg ((evalGlobal F).val.app (op V)) he).trans
      ((eval_res F i (a.symm s)).trans (congrArg (F.val.map i.op) eq))
  kill U m x hm := by
    have hd : U ≤ D (1 : R) := fun p _ => Submonoid.one_mem p.asIdeal.primeCompl
    have eq : numerator (Global F) U m = 0 := by
      apply (isoOn (asIso (evalGlobal F)) U).injective
      rw [map_zero]
      exact (fraction_iff F U m 1 hd 0).mpr (hm.trans (smul_zero _).symm)
    have z : LocalizedModule.mk m (1 : x.val.asIdeal.primeCompl) =
        LocalizedModule.mk (0 : Global F) 1 :=
      (congrFun (Subtype.ext_iff.mp eq) x).trans (by change (0 : LocalizedModule x.val.asIdeal.primeCompl (Global F)) = _; simp)
    obtain ⟨t,ht⟩ := LocalizedModule.mk_eq.mp z
    exact ⟨t,t.property,by simpa using ht⟩

/-- Necessity of the local criterion, for any choice of affine presentation. -/
theorem of_presentation {M : ModuleCat.{u} R} (e : tilde M ≅ F) : Fractions F := by
  let b : M ≅ Global F := ((LinearEquiv.ofBijective (numeratorMap M).hom
    (GLCAffineCartier.Full.numerator_bijective M)).trans (isoOn e ⊤)).toModuleIso
  have h : ((tildeFunctor R).mapIso b).hom ≫ evalGlobal F = e.hom := by
    apply (homEquiv M F).injective
    change homEquiv M F ((tildeFunctor R).map b.hom ≫ evalGlobal F) = _
    rw [homEquiv_naturality_source, evalGlobal, Equiv.apply_symm_apply, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl
  exact of_eval F (IsIso.of_isIso_fac_left h)

theorem iff_presented :
    Fractions F ↔ ∃ M : ModuleCat.{u} R, Nonempty (tilde M ≅ F) :=
  ⟨fun h => ⟨Global F, ⟨presentation F h⟩⟩,
   fun ⟨_,⟨e⟩⟩ => of_presentation F e⟩

theorem iff_eval : Fractions F ↔ IsIso (evalGlobal F) :=
  ⟨fun h => (presentation_hom F h) ▸ (presentation F h).isIso_hom, of_eval F⟩

end
end GLCAffineFractions

/-!
# Principal denominators from local presentations on the affine site

The two powers in `finite_clear` clear local sections and then discrepancies
on overlaps. Compactness supplies a finite principal refinement in `of_cover`.
The site results below use Mathlib's actual slice presentations. In the
finite case `of_finite_presentation` still assumes right exactness on
principal sections. For locally split finite generator maps even that
hypothesis disappears. See Stacks Project, Tags 01BD and 01I7.
-/

open GLCAffineFractions

namespace GLCAffineLocalFractions
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 600

variable {R : Type u} [CommRing R]
local notation "O" => Opens (PrimeSpectrum.Top R)
local notation "D" => PrimeSpectrum.basicOpen
variable (F : (Spec (CommRingCat.of R)).Modules)

/-- Restriction of sections, linear over the original affine ring. -/
abbrev res {U V : O} (h : V ≤ U) := restrictOn F (homOfLE h)

private theorem tower {U V W : O} (i : V ≤ U) (j : W ≤ V) (s : moduleOn F U) :
    res F j (res F i s) = res F (j.trans i) s := by
  change F.val.presheaf.map (homOfLE j).op (F.val.presheaf.map (homOfLE i).op s) = _
  rw [← ConcreteCategory.comp_apply, ← F.val.presheaf.map_comp]
  rfl

/-- Local consequences of exactness on principal opens. Only clearing
denominators and killing the restriction kernel are used. -/
structure ClearOn {U V : O} (j : V ≤ U) (r : R) : Prop where
  lift : ∀ s : moduleOn F V, ∃ (n : ℕ) (a : moduleOn F U),
    res F j a = r ^ n • s
  kill : ∀ a : moduleOn F U, res F j a = 0 →
    ∃ n : ℕ, r ^ n • a = 0

abbrev Clear (U : O) (r : R) := ClearOn F (inf_le_left (a := U) (b := D r)) r

private theorem top_clear (r : R) :
    Clear F ⊤ r = ClearOn F (le_top : D r ≤ ⊤) r :=
  congrArg (fun V => ClearOn F (le_top : V ≤ ⊤) r) (top_inf_eq _)

theorem of_localized {U V : O} (j : V ≤ U) (r : R) (h : IsLocalizedModule (Submonoid.powers r)
    (res F j)) : ClearOn F j r where
  lift s := by
    obtain ⟨⟨a, t⟩, e⟩ := IsLocalizedModule.surj (Submonoid.powers r)
      (res F j) s
    obtain ⟨n, hn⟩ := t.property
    exact ⟨n, a, (show r ^ n = (t : R) from hn).symm ▸ (show res F _ a = (t : R) • s from e.symm)⟩
  kill a ha := by
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers r)
      (res F j)).mp (ha.trans (map_zero _).symm)
    obtain ⟨n, hn⟩ := t.property
    exact ⟨n, (show r ^ n = (t : R) from hn).symm ▸ (show (t : R) • a = 0 from ht.trans (smul_zero _))⟩

private theorem uniform {ι : Type u} [Finite ι] (P : ι → ℕ → Prop)
    (h : ∀ i, ∃ n, P i n) (up : ∀ i n k, P i n → P i (n + k)) :
    ∃ n, ∀ i, P i n := by
  classical
  letI := Fintype.ofFinite ι
  choose n hn using h
  refine ⟨Finset.univ.sup n, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Nat.le.dest (Finset.le_sup (f := n) (Finset.mem_univ i))
  exact hk ▸ up i (n i) k (hn i)

private theorem cover_ext {ι : Type u} (U : ι → O)
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i)
    (V : O) (a b : moduleOn F V)
    (h : ∀ i, res F (inf_le_right (a := U i) (b := V)) a =
      res F (inf_le_right (a := U i) (b := V)) b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj F)
    (fun i => U i ⊓ V) V (fun _ => homOfLE inf_le_right) (by
      intro x hx
      obtain ⟨i, hi⟩ := hc x
      exact Opens.mem_iSup.mpr ⟨i, hi, hx⟩) a b h

/-- Clear on finitely many opens. On overlaps it suffices to know the
kernel assertion. The second exponent corrects disagreements of lifts. -/
theorem finite_clear {ι : Type u} [Finite ι] (U : ι → O)
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i) (r : R)
    (h : ∀ i, Clear F (U i) r)
    (k : ∀ i j (a : moduleOn F (U i ⊓ U j)),
      res F (inf_le_left (a := U i ⊓ U j) (b := D r)) a = 0 →
      ∃ m : ℕ, r ^ m • a = 0) : Clear F ⊤ r := by
  classical
  rw [top_clear]
  constructor
  · intro s
    let t (i : ι) := res F (inf_le_right (a := U i) (b := D r)) s
    obtain ⟨n, hn⟩ := uniform (fun i n => ∃ a : moduleOn F (U i),
        res F (inf_le_left (a := U i) (b := D r)) a = r ^ n • t i)
      (fun i => (h i).lift (t i)) (by
        rintro i n l ⟨a,e⟩
        exact ⟨r ^ l • a, by rw [map_smul, e, pow_add, mul_smul, smul_comm]⟩)
    choose a ha using hn
    let d (p : ι × ι) := res F (inf_le_left (a := U p.1) (b := U p.2)) (a p.1) -
      res F (inf_le_right (a := U p.1) (b := U p.2)) (a p.2)
    obtain ⟨m, hm⟩ := uniform (fun p m => r ^ m • d p = 0) (by
      rintro ⟨i,j⟩
      apply k i j
      let l : (U i ⊓ U j) ⊓ D r ≤ U i ⊓ D r := inf_le_inf_right _ inf_le_left
      let v : (U i ⊓ U j) ⊓ D r ≤ U j ⊓ D r := inf_le_inf_right _ inf_le_right
      have hl := congrArg (res F l) (ha i)
      have hv := congrArg (res F v) (ha j)
      dsimp only [t] at hl hv
      rw [tower, map_smul, tower] at hl hv
      dsimp only [d]
      rw [map_sub, tower, tower, hl, hv, sub_self]) (by
      intro i m l e
      rw [pow_add, mul_smul, smul_comm, e, smul_zero])
    let H := (SheafOfModules.toSheaf _).obj F
    have ok : TopCat.Presheaf.IsCompatible H.val U (fun i => r ^ m • a i) := by
      intro i j
      change res F (inf_le_left (a := U i) (b := U j)) (r ^ m • a i) =
        res F (inf_le_right (a := U i) (b := U j)) (r ^ m • a j)
      have e := hm (i,j)
      dsimp only [d] at e
      rw [map_smul, map_smul]
      exact sub_eq_zero.mp ((smul_sub _ _ _).symm.trans e)
    obtain ⟨b,hb,_⟩ := TopCat.Sheaf.existsUnique_gluing' H U ⊤ (fun _ => homOfLE le_top)
      (fun x _ => Opens.mem_iSup.mpr (hc x)) _ ok
    refine ⟨m+n, b, cover_ext F U hc _ _ _ (fun i => ?_)⟩
    have e : res F (le_top : U i ≤ ⊤) b = r ^ m • a i := hb i
    rw [tower, ← tower F (le_top : U i ≤ ⊤) (inf_le_left (b := D r)), e,
      map_smul, ha, map_smul, pow_add, mul_smul]
  · intro a ha
    obtain ⟨n, hn⟩ := uniform (fun i n => r ^ n • res F (le_top : U i ≤ ⊤) a = 0) (by
      intro i
      apply (h i).kill
      rw [tower, ← tower F (le_top : D r ≤ ⊤) (inf_le_right (a := U i)), ha, map_zero]) (by
      intro i n l e
      rw [pow_add, mul_smul, smul_comm, e, smul_zero])
    refine ⟨n, TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj F)
      U ⊤ (fun _ => homOfLE le_top) (fun x _ => Opens.mem_iSup.mpr (hc x)) _ _ (fun i => ?_)⟩
    change res F (le_top : U i ≤ ⊤) (r ^ n • a) = res F (le_top : U i ≤ ⊤) 0
    rw [map_smul, hn, map_zero]

/-- No global localization hypothesis. Even the principal cover is
extracted from a possibly infinite family of opens. -/
theorem of_cover {ι : Type u} (U : ι → O)
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i)
    (h : ∀ i (g : R), D g ≤ U i → ∀ r : R, Clear F (D g) r) : Fractions F := by
  classical
  have refine_cover (x : PrimeSpectrum R) : ∃ g : R, x ∈ D g ∧ ∃ i, D g ≤ U i := by
    obtain ⟨i, hi⟩ := hc x
    obtain ⟨_, ⟨g, rfl⟩, hg, hU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp (U i).isOpen x hi
    exact ⟨g,hg,i,hU⟩
  choose g hg j hj using refine_cover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (D (g x) : Set (PrimeSpectrum R))) (fun x => (D (g x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hg x⟩)
  have H (r : R) : ClearOn F (le_top : D r ≤ ⊤) r := by
    rw [← top_clear]
    apply finite_clear F (fun x : t => D (g x)) _ _ (fun x => h (j x) _ (hj x) r)
    · intro x y
      have a : Clear F (D (g x) ⊓ D (g y)) r := by
        rw [← PrimeSpectrum.basicOpen_mul]
        apply h (j x)
        rw [PrimeSpectrum.basicOpen_mul]
        exact inf_le_left.trans (hj x)
      exact a.kill
    · intro x
      obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact ⟨⟨y,hy⟩,hx⟩
  constructor
  · intro V s x
    obtain ⟨_, ⟨r, rfl⟩, hx, hr⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp V.isOpen x.val x.property
    obtain ⟨n,a,e⟩ := (H r).lift (res F hr s)
    exact ⟨D r,hx,homOfLE hr,a,r ^ n,fun p hp =>
      pow_mem (show r ∈ p.asIdeal.primeCompl from hp) n,e⟩
  · intro V m x hm
    obtain ⟨_, ⟨r, rfl⟩, hx, hr⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp V.isOpen x.val x.property
    change res F (le_top : V ≤ ⊤) m = 0 at hm
    obtain ⟨n,e⟩ := (H r).kill m (by rw [← tower F (le_top : V ≤ ⊤) hr, hm, map_zero])
    exact ⟨r ^ n,pow_mem (show r ∈ x.val.asIdeal.primeCompl from hx) n,e⟩

private theorem cancel {U : O} {g : R} (hu : U ≤ D g) (n : ℕ)
    (a b : moduleOn F U) (e : g ^ n • a = g ^ n • b) : a = b :=
  (scalar_isUnit U (g ^ n) (fun p hp =>
    pow_mem (show g ∈ p.asIdeal.primeCompl from hu hp) n)).smul_left_cancel.mp e

/-- Restrict the global tests to a nested pair D(g r) inside D(g). -/
theorem nested (h : ∀ r : R, ClearOn F (le_top : D r ≤ ⊤) r) (g r : R) :
    Clear F (D g) r := by
  have c : ClearOn F (le_top : D g ⊓ D r ≤ ⊤) (g * r) := by
    rw [← PrimeSpectrum.basicOpen_mul]
    exact h _
  constructor
  · intro s
    obtain ⟨n,a,e⟩ := c.lift s
    let d : D g ≤ D (g ^ n) := fun p hp =>
      pow_mem (show g ∈ p.asIdeal.primeCompl from hp) n
    let b : moduleOn F (D g) := quotient (G := F) (𝟙 (Global F)) (D g) a (g ^ n) d
    refine ⟨n, b, cancel F (g := g) inf_le_left n _ _ ?_⟩
    rw [← map_smul]
    have z : g ^ n • b = res F le_top a := scalar_quotient (G := F)
      (𝟙 (Global F)) (D g) a (g ^ n) d
    rw [z, tower, e, mul_pow, mul_smul]
  · intro b hb
    obtain ⟨m,a,e⟩ := (h g).lift b
    obtain ⟨n,en⟩ := c.kill a (by rw [← tower F (le_top : D g ≤ ⊤) inf_le_left,
      e, map_smul, hb, smul_zero])
    refine ⟨n, cancel F (le_refl (D g)) m _ _ ?_⟩
    rw [smul_zero, smul_comm, ← e]
    apply cancel F (le_refl (D g)) n
    rw [smul_zero, ← mul_smul, ← mul_pow, ← map_smul, en, map_zero]

open CategoryTheory.Limits

/-- A principal refinement is taken inside a slice of the actual site. -/
abbrev obj {X U : O} (h : U ≤ X) : (Over X)ᵒᵖ := op (Over.mk (homOfLE h))

/-- Coefficients act via constant sections on the underlying open. -/
abbrev scale {X U : O} {P : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X)}
    (h : U ≤ X) (t : R) (a : P.val.obj (obj h)) : P.val.obj (obj h) :=
  StructureSheaf.toOpen R U t • a

abbrev down {X U V : O} (P : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X))
    (h : U ≤ X) (j : V ≤ U) :=
  P.val.map (Over.homMk (homOfLE j) (V := (obj h).unop)
    (U := (obj (j.trans h)).unop) (Subsingleton.elim _ _)).op

/-- Local denominators for a free term on its own slice. -/
structure FreeClear {X U V : O} (P : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X))
    (h : U ≤ X) (j : V ≤ U) (r : R) : Prop where
  lift : ∀ s : P.val.obj (obj (j.trans h)), ∃ (n : ℕ) (a : P.val.obj (obj h)),
    down P h j a = scale (P := P) (j.trans h) (r ^ n) s
  kill : ∀ a : P.val.obj (obj h), down P h j a = 0 →
    ∃ n : ℕ, scale (P := P) h (r ^ n) a = 0

private theorem scale_map {X U : O} {P Q : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X)}
    (p : P ⟶ Q) (h : U ≤ X) (t : R) (a : P.val.obj (obj h)) :
    p.val.app (obj h) (scale (P := P) h t a) = scale (P := Q) h t (p.val.app (obj h) a) :=
  (p.val.app (obj h)).hom.map_smul (StructureSheaf.toOpen R U t) a

private theorem down_map {X U V : O} {P Q : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X)}
    (p : P ⟶ Q) (h : U ≤ X) (j : V ≤ U) (a : P.val.obj (obj h)) :
    down Q h j (p.val.app (obj h) a) =
      p.val.app (obj (j.trans h)) (down P h j a) :=
  congrArg (fun k => k a) (p.val.naturality
    (Over.homMk (homOfLE j) (V := (obj h).unop)
      (U := (obj (j.trans h)).unop) (Subsingleton.elim _ _)).op).symm

set_option quotPrecheck false
local notation "OS" => SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf

local notation "S[" U "]" => ((Spec.structureSheaf R).val.obj (op U))

theorem unit_local (r : R) :
    IsLocalizedModule (Submonoid.powers r)
      (restrictOn OS (homOfLE (le_top : D r ≤ ⊤))) := by
  let a : R ≃ₗ[R] Global OS := LinearEquiv.ofBijective
    (Algebra.linearMap R (S[⊤])) (ConcreteCategory.bijective_of_isIso
      (StructureSheaf.toOpen R ⊤))
  let b : R →ₗ[R] moduleOn OS (D r) := Algebra.linearMap R (S[D r])
  haveI : IsLocalizedModule (Submonoid.powers r) b :=
    inferInstanceAs (IsLocalizedModule (Submonoid.powers r) (Algebra.linearMap R (S[D r])))
  refine localized_of_square _ b _ a (LinearEquiv.refl R _) ?_
  apply LinearMap.ext
  intro x
  exact (CategoryTheory.congr_fun (StructureSheaf.toOpen_res R ⊤ (D r) (homOfLE le_top)) x).symm

theorem unit_clear (X : O) (g : R) (h : D g ≤ X) (r : R) :
    FreeClear (SheafOfModules.unit ((Spec (CommRingCat.of R)).ringCatSheaf.over X))
      h (inf_le_left (a := D g) (b := D r)) r := by
  have c := nested OS (fun t => of_localized OS le_top t (unit_local t)) g r
  exact ⟨c.lift,c.kill⟩

private theorem sum_apply {X U : O} {P Q : SheafOfModules.{u}
    ((Spec (CommRingCat.of R)).ringCatSheaf.over X)} {I : Type u}
    (s : Finset I) (f : I → (P ⟶ Q)) (h : U ≤ X) (a : P.val.obj (obj h)) :
    (∑ i ∈ s, f i).val.app (obj h) a = ∑ i ∈ s, (f i).val.app (obj h) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

private theorem resolve {X U : O} (P : SheafOfModules.{u}
    ((Spec (CommRingCat.of R)).ringCatSheaf.over X)) (I : Type u) [Fintype I] [DecidableEq I]
    [HasCoproduct (fun _ : I => P)] (h : U ≤ X)
    (a : (∐ fun _ : I => P).val.obj (obj h)) :
    (∑ i : I, (Sigma.ι (fun _ : I => P) i).val.app (obj h)
      ((Sigma.π (fun _ : I => P) i).val.app (obj h) a)) = a := by
  let B := fun _ : I => P
  have e : ∑ i : I, Sigma.π B i ≫ Sigma.ι B i = 𝟙 _ := by
    apply Sigma.hom_ext
    intro i
    rw [Preadditive.comp_sum, Finset.sum_eq_single i, Sigma.ι_π_eq_id_assoc, Category.comp_id]
    · intro j _ hj
      rw [Sigma.ι_π_of_ne_assoc _ (Ne.symm hj), zero_comp]
    · simp
  have z := sum_apply Finset.univ (fun i => Sigma.π B i ≫ Sigma.ι B i) h a
  rw [e] at z
  exact z.symm

private theorem down_scale {X U V : O}
    (P : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X))
    (h : U ≤ X) (j : V ≤ U) (t : R) (b : P.val.obj (obj h)) :
    down P h j (scale (P := P) h t b) =
      scale (P := P) (j.trans h) t (down P h j b) := by
  let i := (Over.homMk (homOfLE j) (V := (obj h).unop)
    (U := (obj (j.trans h)).unop) (Subsingleton.elim _ _)).op
  refine (P.val.map_smul i (StructureSheaf.toOpen R U t) b).trans ?_
  exact congrArg (fun v : (Spec.structureSheaf R).val.obj (op V) =>
    v • down P h j b) (CategoryTheory.congr_fun
      (StructureSheaf.toOpen_res R U V (homOfLE j)) t)

private theorem combine {X U : O}
    (P : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X))
    (h : U ≤ X) (r t : R) (a : P.val.obj (obj h)) :
    scale (P := P) h (t * r) a = scale (P := P) h r (scale (P := P) h t a) := by
  unfold scale
  rw [mul_comm, map_mul, mul_smul]

theorem coproduct_clear {X U V : O}
    (P : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X))
    (I : Type u) [Finite I] [HasCoproduct (fun _ : I => P)]
    (h : U ≤ X) (j : V ≤ U) (r : R) (c : FreeClear P h j r) :
    FreeClear (∐ fun _ : I => P) h j r := by
  classical
  letI := Fintype.ofFinite I
  let B := fun _ : I => P
  constructor
  · intro s
    let t (i : I) := (Sigma.π B i).val.app (obj (j.trans h)) s
    obtain ⟨n,hn⟩ := uniform (fun i n => ∃ a : P.val.obj (obj h),
        down P h j a = scale (P := P) (j.trans h) (r ^ n) (t i)) (fun i => c.lift (t i))
      (by
        rintro i n k ⟨a,e⟩
        refine ⟨scale (P := P) h (r ^ k) a, ?_⟩
        rw [down_scale, e, pow_add, combine])
    choose a ha using hn
    refine ⟨n, ∑ i, (Sigma.ι B i).val.app (obj h) (a i), ?_⟩
    rw [map_sum]
    calc
      _ = ∑ i, scale (P := ∐ B) (j.trans h) (r ^ n)
          ((Sigma.ι B i).val.app (obj (j.trans h)) (t i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [down_map, ha, scale_map]
      _ = _ := by
        unfold scale
        rw [← Finset.smul_sum, show (∑ i, (Sigma.ι B i).val.app (obj (j.trans h)) (t i))
          = s from resolve P I _ s]
  · intro a ha
    let b (i : I) := (Sigma.π B i).val.app (obj h) a
    obtain ⟨n,hn⟩ := uniform (fun i n => scale (P := P) h (r ^ n) (b i) = 0)
      (fun i => c.kill (b i) (by unfold b; rw [down_map, ha, map_zero]))
      (by
        intro i n k e
        rw [pow_add, combine, e]
        exact smul_zero _)
    refine ⟨n, ?_⟩
    rw [← resolve P I h a]
    unfold scale
    rw [Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact (scale_map (Sigma.ι B i) h (r ^ n) (b i)).symm.trans
      ((congrArg ((Sigma.ι B i).val.app _) (hn i)).trans (map_zero _))

/-- Right exactness at the indicated open, for the given two sheaf maps. -/
def PresentedAt {X U : O}
    {P Q : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X)}
    (d : Q ⟶ P) (p : P ⟶ F.over X) (h : U ≤ X) : Prop :=
  Function.Exact (d.val.app (obj h)) (p.val.app (obj h)) ∧
    Function.Surjective (p.val.app (obj h))

theorem clear_cokernel {X U V : O}
    {P Q : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X)}
    (d : Q ⟶ P) (p : P ⟶ F.over X) (h : U ≤ X) (j : V ≤ U) (r : R)
    (e : PresentedAt F d p h) (e' : PresentedAt F d p (j.trans h))
    (hp : FreeClear P h j r) (hq : FreeClear Q h j r) : ClearOn F j r where
  lift s := by
    obtain ⟨a, rfl⟩ := e'.2 s
    obtain ⟨n,b,hb⟩ := hp.lift a
    refine ⟨n, p.val.app (obj h) b, ?_⟩
    exact (down_map p h j b).trans ((congrArg (p.val.app _) hb).trans
      (scale_map p _ _ _))
  kill a ha := by
    obtain ⟨b,rfl⟩ := e.2 a
    obtain ⟨c,hc⟩ := (e'.1 (down P h j b)).mp ((down_map p h j b).symm.trans ha)
    obtain ⟨n,y,hy⟩ := hq.lift c
    have hz : down P h j (scale (P := P) h (r ^ n) b - d.val.app (obj h) y) = 0 := by
      rw [map_sub, down_map, hy, scale_map, hc, sub_eq_zero]
      let i := (Over.homMk (homOfLE j) (V := (obj h).unop)
        (U := (obj (j.trans h)).unop) (Subsingleton.elim _ _)).op
      refine (P.val.map_smul i (StructureSheaf.toOpen R U (r ^ n)) b).trans ?_
      exact congrArg (fun t : (Spec.structureSheaf R).val.obj (op V) =>
        t • down P h j b) (CategoryTheory.congr_fun
          (StructureSheaf.toOpen_res R U V (homOfLE j)) (r ^ n))
    obtain ⟨m,hm⟩ := hp.kill _ hz
    have z := congrArg (p.val.app (obj h)) hm
    have z' := (e.1 (d.val.app (obj h) y)).mpr ⟨y,rfl⟩
    rw [scale_map, map_sub, scale_map, z', sub_zero, map_zero] at z
    exact ⟨m+n, by rw [pow_add, mul_smul]; exact z⟩

/-- A split generator map suffices, with no assumption on sections of
its kernel. The splitting need only exist on this slice. -/
theorem clear_retract {X U V : O}
    {P : SheafOfModules.{u} ((Spec (CommRingCat.of R)).ringCatSheaf.over X)}
    (p : P ⟶ F.over X) (s : F.over X ⟶ P) (e : s ≫ p = 𝟙 _)
    (h : U ≤ X) (j : V ≤ U) (r : R) (c : FreeClear P h j r) : ClearOn F j r := by
  have E {W : O} (w : W ≤ X) (a : moduleOn F W) :
      p.val.app (obj w) (s.val.app (obj w) a) = a :=
    congrArg (fun f : F.over X ⟶ F.over X => f.val.app (obj w) a) e
  constructor
  · intro a
    obtain ⟨n,b,hb⟩ := c.lift (s.val.app (obj (j.trans h)) a)
    refine ⟨n, p.val.app (obj h) b, ?_⟩
    change down (F.over X) h j _ = scale (P := F.over X) (j.trans h) (r ^ n) a
    rw [down_map, hb, scale_map, E]
  · intro a ha
    have z : down (F.over X) h j a = 0 := ha
    obtain ⟨n,hn⟩ := c.kill (s.val.app (obj h) a) (by rw [down_map, z, map_zero])
    have b := congrArg (p.val.app (obj h)) hn
    rw [scale_map, E, map_zero] at b
    exact ⟨n,b⟩

/-- Local line frames on the slices suffice without any condition on
their transition functions. -/
theorem of_line {ι : Type u} (U : ι → O)
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i)
    (frame : ∀ i, Nonempty (SheafOfModules.unit
        ((Spec (CommRingCat.of R)).ringCatSheaf.over (U i)) ≅ F.over (U i))) :
    Fractions F := by
  apply of_cover F U hc
  intro i g hg r
  obtain ⟨e⟩ := frame i
  exact clear_retract F e.hom e.inv e.inv_hom_id hg inf_le_left r (unit_clear _ g hg r)

-- Keep the slice instances used in Mathlib’s definition explicit to avoid
-- rebuilding sheafification instances at each projection.
set_option synthInstance.maxHeartbeats 90000
variable [∀ X : (Spec (CommRingCat.of R)).Opens,
  HasWeakSheafify ((Opens.grothendieckTopology (Spec (CommRingCat.of R)).carrier).over X) AddCommGrp.{u}]
  [∀ X : (Spec (CommRingCat.of R)).Opens,
  ((Opens.grothendieckTopology (Spec (CommRingCat.of R)).carrier).over X).WEqualsLocallyBijective AddCommGrp.{u}]
  [∀ X : (Spec (CommRingCat.of R)).Opens,
  ((Opens.grothendieckTopology (Spec (CommRingCat.of R)).carrier).over X).HasSheafCompose
    (forget₂ RingCat.{u} AddCommGrp.{u})]

/-- The two obligations on a slice presentation. Sections of the
presentation are right exact on principal opens. On the two free sheaves
only, principal restrictions satisfy the denominator tests. -/
def SectionTest {X : O} (A : (F.over X).Presentation) : Prop :=
  let p := A.generators.π
  let d := A.relations.π ≫ kernel.ι p
  (∀ (g : R) (h : D g ≤ X), PresentedAt F d p h) ∧
    ∀ (g : R) (h : D g ≤ X) (r : R),
      FreeClear (SheafOfModules.free (R := (Spec (CommRingCat.of R)).ringCatSheaf.over X) A.generators.I) h
        (inf_le_left (a := D g) (b := D r)) r ∧
      FreeClear (SheafOfModules.free (R := (Spec (CommRingCat.of R)).ringCatSheaf.over X) A.relations.I) h
        (inf_le_left (a := D g) (b := D r)) r

theorem of_data (q : F.QuasicoherentData) (h : ∀ i, SectionTest F (q.presentation i)) :
    Fractions F := by
  apply of_cover F q.X
  · intro x
    obtain ⟨V, _, ⟨i, ⟨f⟩⟩, hx⟩ := q.coversTop ⊤ x trivial
    exact ⟨i, leOfHom f hx⟩
  intro i g hg r
  obtain ⟨e,a⟩ := h i
  obtain ⟨hp,hq⟩ := a g hg r
  refine clear_cokernel F _ _ hg inf_le_left r (e g hg) ?_ hp hq
  have b : ∀ (V : O), (∃ t : R, D t = V) → ∀ j : V ≤ q.X i,
      PresentedAt F ((q.presentation i).relations.π ≫ kernel.ι (q.presentation i).generators.π)
        (q.presentation i).generators.π j := by
    rintro _ ⟨t,rfl⟩
    exact e t
  exact b _ ⟨g * r, PrimeSpectrum.basicOpen_mul _ _⟩ _

theorem of_quasicoherent [h : F.IsQuasicoherent]
    (onSlice : let q := h.nonempty_quasicoherentData.some
               ∀ i, SectionTest F (q.presentation i)) : Fractions F :=
  of_data F h.nonempty_quasicoherentData.some onSlice

/-- With finitely many generators and relations there is no free-sheaf
hypothesis left. Right exactness is required only on principal subopens. -/
theorem of_finite_data (q : F.QuasicoherentData)
    (fin : ∀ i, Finite (q.presentation i).generators.I ∧ Finite (q.presentation i).relations.I)
    (test : ∀ i (g : R) (h : D g ≤ q.X i),
      PresentedAt F ((q.presentation i).relations.π ≫ kernel.ι (q.presentation i).generators.π)
        (q.presentation i).generators.π h) : Fractions F := by
  apply of_data F q
  intro i
  refine ⟨test i, ?_⟩
  intro g hg r
  obtain ⟨a,b⟩ := fin i
  exact ⟨coproduct_clear _ _ _ _ _ (unit_clear _ g hg r),
    coproduct_clear _ _ _ _ _ (unit_clear _ g hg r)⟩

/-- A genuinely local case of the site criterion. If the finite free
generator epimorphisms split on their slices, no hypothesis on sections
or relations is necessary. -/
theorem of_split_generators (q : F.LocalGeneratorsData)
    (split : ∀ i, Finite (q.generators i).I ∧ IsSplitEpi (q.generators i).π) :
    Fractions F := by
  apply of_cover F q.X
  · intro x
    obtain ⟨V, _, ⟨i, ⟨f⟩⟩, hx⟩ := q.coversTop ⊤ x trivial
    exact ⟨i, leOfHom f hx⟩
  intro i g hg r
  obtain ⟨fin, epi⟩ := split i
  exact clear_retract F _ _ (IsSplitEpi.id (q.generators i).π) hg inf_le_left r
    (coproduct_clear _ (q.generators i).I _ _ _ (unit_clear _ g hg r))

/-- For the finite-presentation class, only check sectionwise right
exactness for the presentation selected by Mathlib. -/
theorem of_finite_presentation [F.IsFinitePresentation]
    (test : let q := F.quasicoherentDataOfIsFinitePresentation
            ∀ i (g : R) (h : D g ≤ q.X i),
              PresentedAt F ((q.presentation i).relations.π ≫ kernel.ι (q.presentation i).generators.π)
                (q.presentation i).generators.π h) : Fractions F :=
  of_finite_data F F.quasicoherentDataOfIsFinitePresentation
    (fun _ => ⟨inferInstance, inferInstance⟩) test

end
end GLCAffineLocalFractions

/-!
# Cokernels and principal sections on an affine chart

The affine mapping property gives the sheaf cokernel against *all*
module sheaves. Independently, compactness of D(r) and the radical of
the ideal of possible multipliers identify its sections with localization.
Thus localization exactness applies to the actual section maps.

A Mathlib `Presentation` on Spec R yields right exactness on every D(r).
On a cover, `of_presentations` allows distinct ambient models on each
open. The following slice argument bypasses the need for an ambient
extension when starting from Mathlib’s `IsQuasicoherent`.
See Stacks Project, Tags 01BD and 01I7.
-/

namespace GLCAffineCokernel
open CategoryTheory.Limits GLCAffineTildeMap GLCAffineCartier.Full
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 570000
set_option maxRecDepth 600

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
local notation "D" => PrimeSpectrum.basicOpen
set_option quotPrecheck false
local notation "S[" V "]" => (tildeInModuleCat M).obj (op V)

private theorem kill_num (m : M) (g : R)
    (h : ∀ y ∈ D g, LocalizedModule.mk m (1 : y.asIdeal.primeCompl) = 0) :
    ∃ n : ℕ, g ^ n • m = 0 := by
  obtain ⟨n, hn⟩ := kill_global M (Tilde.toOpen M ⊤ m) g h
  refine ⟨n, GLCAffineCartier.Geometry.numerator_injective M ?_⟩
  change (Tilde.toOpen M ⊤).hom (g ^ n • m) = (Tilde.toOpen M ⊤).hom 0
  rw [map_smul, map_zero]
  exact hn

private theorem local_num (r : R) (s : S[D r]) (x : D r) :
    ∃ (g d : R) (m : M) (_ : x.val ∈ D g) (_ : d ∉ x.val.asIdeal) (hg : D g ≤ D r),
      ∀ (y) (hy : y ∈ D g), d • s.val ⟨y, hg hy⟩ =
        LocalizedModule.mk m (1 : y.asIdeal.primeCompl) := by
  obtain ⟨U,hx,i,m,d,hd,e⟩ := Tilde.exists_const M _ s x.val x.property
  obtain ⟨_,⟨g,rfl⟩,h,hU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen x.val hx
  refine ⟨g,d,m,h,hd x.val hx,le_trans hU i.le,?_⟩
  intro y hy
  have a : s.val ⟨y,i.le (hU hy)⟩ = LocalizedModule.mk m
      (⟨d,hd y (hU hy)⟩ : y.asIdeal.primeCompl) :=
    congrFun (Subtype.ext_iff.mp e.symm) ⟨y,hU hy⟩
  rw [a, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  exact ⟨1, by simp⟩

/-- Annihilate a section on D(r) vanishing on D(f), uniformly over D(r). -/
private theorem kill (r : R) (s : S[D r]) (f : R) (hf : D f ≤ D r)
    (h : ∀ y (hy : y ∈ D f), s.val ⟨y,hf hy⟩ = 0) : ∃ n : ℕ, f ^ n • s = 0 := by
  classical
  have point (x : D r) :
      ∃ (g : R) (n : ℕ), x.val ∈ D g ∧ ∀ y : D r, y.val ∈ D g → f ^ n • s.val y = 0 := by
    obtain ⟨g,d,m,hg,hd,le,hs⟩ := local_num M r s x
    obtain ⟨n,hn⟩ := kill_num M m (f * g) (by
      rw [PrimeSpectrum.basicOpen_mul]
      intro y hy
      rw [← hs y hy.2, h y hy.1, smul_zero])
    refine ⟨g * d,n,?_,?_⟩
    · rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨hg,hd⟩
    rw [PrimeSpectrum.basicOpen_mul]
    rintro ⟨y,hy₀⟩ hy
    apply LocalizedModule.eq_zero_of_smul_eq_zero d hy.2
    rw [smul_comm, hs y hy.1]
    apply LocalizedModule.eq_zero_of_smul_eq_zero (g ^ n)
      (pow_mem (show g ∈ y.asIdeal.primeCompl from hy.1) n)
    rw [smul_comm, ← mul_smul, ← mul_pow, LocalizedModule.smul'_mk, hn]
    simp
  choose g n hg hn using point
  obtain ⟨t, ht⟩ := (PrimeSpectrum.isCompact_basicOpen r).elim_finite_subcover
    (fun x => (D (g x) : Set (PrimeSpectrum R))) (fun x => (D (g x)).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hg ⟨x,hx⟩⟩)
  refine ⟨t.sup n, Subtype.ext (funext fun y => ?_)⟩
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (ht y.property)
  obtain ⟨k,hk⟩ := Nat.le.dest (Finset.le_sup (f := n) hx)
  change f ^ (t.sup n) • s.val y = 0
  rw [← hk, pow_add, mul_smul, smul_comm, hn x y hy, smul_zero]

/-- Principal sections of the actual associated sheaf are the module
localization. The ideal of multipliers clearing a section contains a
power of r, by testing primes in D(r). -/
theorem localized (r : R) :
    IsLocalizedModule (Submonoid.powers r) (Tilde.toOpen M (D r)).hom where
  map_units t := by
    obtain ⟨n, hn⟩ := t.property
    rw [Module.End.isUnit_iff]
    have hu := scalar_isUnit (R := R) (D r) t (fun p hp =>
      hn ▸ pow_mem (show r ∈ p.asIdeal.primeCompl from hp) n)
    exact hu.smul_bijective (β := (tilde M).val.obj (op (D r)))
  surj' s := by
    let L := (Tilde.toOpen M (D r)).hom
    let J : Ideal R := L.range.comap (LinearMap.toSpanSingleton R (S[D r]) s)
    have rad : r ∈ J.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro I ⟨le,hI⟩
      by_contra hr
      let x : PrimeSpectrum R := ⟨I,hI⟩
      obtain ⟨g,d,m,hg,hd,inc,hs⟩ := local_num M r s ⟨x,hr⟩
      obtain ⟨n,hn⟩ := kill M r (d • s - L m) g inc (by
        intro y hy
        exact sub_eq_zero.mpr (hs y hy))
      have mem : g ^ n * d ∈ J := by
        change ∃ b : M, L b = (g ^ n * d) • s
        rw [smul_sub, sub_eq_zero] at hn
        exact ⟨g ^ n • m, by rw [map_smul, mul_smul, hn]⟩
      exact (mul_mem (pow_mem (show g ∈ x.asIdeal.primeCompl from hg) n)
        (show d ∈ x.asIdeal.primeCompl from hd)) (le mem)
    obtain ⟨n,hn⟩ := rad
    change ∃ a, L a = r ^ n • s at hn
    obtain ⟨a,ha⟩ := hn
    exact ⟨⟨a,⟨r ^ n,n,rfl⟩⟩,ha.symm⟩
  exists_of_eq {a b} e := by
    have z : (Tilde.toOpen M (D r)).hom (a - b) = 0 := by
      rw [map_sub,e,sub_self]
    obtain ⟨n,hn⟩ := kill_num M (a-b) r (fun y hy =>
      congrFun (Subtype.ext_iff.mp z) ⟨y,hy⟩)
    rw [smul_sub, sub_eq_zero] at hn
    exact ⟨⟨r ^ n,n,rfl⟩,hn⟩

variable {M} {N : ModuleCat.{u} R} (f : M ⟶ N)

attribute [local instance] localized

/-- The comparison is with the prescribed section map, via the canonical
numerator homomorphisms on both sides. -/
theorem map_on_basic (r : R) :
    onSections f.hom (D r) = IsLocalizedModule.map (Submonoid.powers r)
      (Tilde.toOpen M (D r)).hom (Tilde.toOpen N (D r)).hom f.hom := by
  apply LinearMap.ext
  intro a
  obtain ⟨⟨x,t⟩,e⟩ := IsLocalizedModule.surj (Submonoid.powers r) (Tilde.toOpen M (D r)).hom a
  apply ((Module.End.isUnit_iff _).mp ((localized N r).map_units t)).injective
  simp only [Module.algebraMap_end_apply, ← map_smul]
  change (t : R) • a = Tilde.toOpen M (D r) x at e
  rw [e, onSections_toOpen]
  exact (IsLocalizedModule.map_apply (Submonoid.powers r)
    (Tilde.toOpen M (D r)).hom (Tilde.toOpen N (D r)).hom f.hom x).symm

abbrev quotientModule := ModuleCat.of R (N ⧸ LinearMap.range f.hom)

abbrev projection : N ⟶ quotientModule f :=
  ModuleCat.ofHom (LinearMap.range f.hom).mkQ

theorem map_right_exact {P : ModuleCat.{u} R} (p : N ⟶ P)
    (he : Function.Exact f p) (hs : Function.Surjective p) (r : R) :
    Function.Exact (((tildeFunctor R).map f).val.app (op (D r)))
      (((tildeFunctor R).map p).val.app (op (D r))) ∧
    Function.Surjective (((tildeFunctor R).map p).val.app (op (D r))) := by
  change Function.Exact (onSections f.hom (D r)) (onSections p.hom (D r)) ∧
    Function.Surjective (onSections p.hom (D r))
  rw [map_on_basic f, map_on_basic p]
  exact ⟨IsLocalizedModule.map_exact (Submonoid.powers r)
      (Tilde.toOpen M (D r)).hom (Tilde.toOpen N (D r)).hom
      (Tilde.toOpen P (D r)).hom f.hom p.hom he,
    IsLocalizedModule.map_surjective (Submonoid.powers r) (Tilde.toOpen N (D r)).hom
      (Tilde.toOpen P (D r)).hom p.hom hs⟩

/-- Exactness and surjectivity on the actual associated sheaves. -/
theorem sections (r : R) :
    Function.Exact (((tildeFunctor R).map f).val.app (op (D r)))
      (((tildeFunctor R).map (projection f)).val.app (op (D r))) ∧
    Function.Surjective (((tildeFunctor R).map (projection f)).val.app (op (D r))) :=
  map_right_exact f (projection f) (fun _ => Submodule.Quotient.mk_eq_zero _)
    (Submodule.mkQ_surjective _) r

private theorem transpose_zero (P : ModuleCat.{u} R) (F : (Spec (CommRingCat.of R)).Modules) :
    homEquiv P F 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem condition :
    (tildeFunctor R).map f ≫ (tildeFunctor R).map (projection f) = 0 := by
  apply (homEquiv M _).injective
  rw [homEquiv_naturality_source, transpose_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.comp_apply, homEquiv_apply]
  have hz : ((tildeFunctor R).map (projection f)).val.app (op ⊤)
      (GLCAffineTildeHomUnique.numerator N ⊤ (f x)) =
        (Tilde.toOpen (quotientModule f) ⊤).hom (projection f (f x)) :=
    onSections_toOpen (projection f).hom ⊤ (f x)
  refine hz.trans ?_
  rw [show projection f (f x) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩,
    map_zero]
  rfl

/-- The genuine module-sheaf cokernel. Test against an arbitrary target
via the affine mapping property, with no exactness assumption on sections. -/
def isCokernel : IsColimit (CokernelCofork.ofπ
    ((tildeFunctor R).map (projection f)) (condition f)) := by
  haveI : Epi (projection f) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  haveI : Epi ((tildeFunctor R).map (projection f)) := by
    constructor
    intro F a b e
    apply (GLCAffineTildeHomEquiv.homEquiv (quotientModule f) F).injective
    apply (cancel_epi (projection f)).mp
    rw [← homEquiv_naturality_source, ← homEquiv_naturality_source, e]
  apply CokernelCofork.IsColimit.ofπ'
  intro F a ha
  have e : f ≫ homEquiv N F a = 0 := by
    rw [← homEquiv_naturality_source, ha, transpose_zero]
  obtain ⟨b,hb⟩ := CokernelCofork.IsColimit.desc' (ModuleCat.cokernelIsColimit f) _ e
  refine ⟨(GLCAffineTildeHomEquiv.homEquiv (quotientModule f) F).symm b, (homEquiv N F).injective ?_⟩
  rw [homEquiv_naturality_source, Equiv.apply_symm_apply]
  exact hb

/-- Compare with any supplied sheaf cokernel, respecting its quotient map. -/
def compare {F : (Spec (CommRingCat.of R)).Modules} (p : tilde N ⟶ F)
    (w : (tildeFunctor R).map f ≫ p = 0)
    (c : IsColimit (CokernelCofork.ofπ p w)) : tilde (quotientModule f) ≅ F :=
  (isCokernel f).coconePointUniqueUpToIso c

theorem compare_π {F : (Spec (CommRingCat.of R)).Modules} (p : tilde N ⟶ F)
    (w : (tildeFunctor R).map f ≫ p = 0)
    (c : IsColimit (CokernelCofork.ofπ p w)) :
    (tildeFunctor R).map (projection f) ≫ (compare f p w c).hom = p :=
  (isCokernel f).comp_coconePointUniqueUpToIso_hom c WalkingParallelPair.one

/-- Right exactness for an arbitrary sheaf morphism between associated
modules, and any realization of its cokernel on Spec R. -/
theorem right_exact {F : (Spec (CommRingCat.of R)).Modules}
    (d : tilde M ⟶ tilde N) (p : tilde N ⟶ F) (w : d ≫ p = 0)
    (c : IsColimit (CokernelCofork.ofπ p w)) (r : R) :
    Function.Exact (d.val.app (op (D r))) (p.val.app (op (D r))) ∧
      Function.Surjective (p.val.app (op (D r))) := by
  obtain ⟨a, rfl⟩ := tilde_full M d
  let e := GLCAffineReuse.isoOn (compare a p w c) (D r)
  have h (x : (tilde N).val.obj (op (D r))) :
      e (((tildeFunctor R).map (projection a)).val.app (op (D r)) x) =
        p.val.app (op (D r)) x :=
    congrArg (fun z : tilde N ⟶ F => z.val.app (op (D r)) x) (compare_π a p w c)
  obtain ⟨he,hs⟩ := sections a r
  constructor
  · intro x
    rw [← h]
    exact e.map_eq_zero_iff.trans (he x)
  · intro y
    obtain ⟨x,hx⟩ := hs (e.symm y)
    exact ⟨x,(h x).symm.trans ((congrArg e hx).trans (e.apply_symm_apply y))⟩

/-- The canonical categorical sheaf cokernel with its comparison in the
direction from the algebraic quotient. -/
def cokernelIso [HasCokernel ((tildeFunctor R).map f)] :
    tilde (quotientModule f) ≅ Limits.cokernel ((tildeFunctor R).map f) :=
  compare f _ (cokernel.condition _) (cokernelIsCokernel _)

theorem cokernelIso_π [HasCokernel ((tildeFunctor R).map f)] :
    (tildeFunctor R).map (projection f) ≫ (cokernelIso f).hom =
      cokernel.π ((tildeFunctor R).map f) :=
  compare_π f _ _ (cokernelIsCokernel _)

/-- Test a cokernel in arbitrary associated-module coordinates. -/
theorem framed {Q P F : (Spec (CommRingCat.of R)).Modules}
    (e : tilde M ≅ Q) (b : tilde N ≅ P) (d : Q ⟶ P) (p : P ⟶ F) (w : d ≫ p = 0)
    (c : IsColimit (CokernelCofork.ofπ p w)) :
    GLCAffineFractions.Fractions F ∧ ∀ r : R,
    Function.Exact (d.val.app (op (D r))) (p.val.app (op (D r))) ∧
      Function.Surjective (p.val.app (op (D r))) := by
  let a := e.hom ≫ d ≫ b.inv
  have h : ∀ ⦃W : (Spec (CommRingCat.of R)).Modules⦄ (t : P ⟶ W),
      d ≫ t = 0 ↔ a ≫ b.hom ≫ t = 0 := by
    intro W t
    simp only [a, Category.assoc, b.inv_hom_id_assoc]
    rw [← cancel_epi e.hom, comp_zero]
  have c' := CokernelCofork.isColimitOfIsColimitOfIff c a b h
  have wa : a ≫ b.hom ≫ p = 0 := (h p).mp w
  constructor
  · obtain ⟨k,hk⟩ := GLCAffineCartier.Full.tilde_full M a
    have z (t : tilde M ⟶ tilde N) (ht : t = a) :
        ∃ w' : t ≫ b.hom ≫ p = 0, Nonempty (IsColimit (CokernelCofork.ofπ _ w')) := by
      subst t
      exact ⟨wa,⟨c'⟩⟩
    obtain ⟨w',⟨c''⟩⟩ := z _ hk
    exact GLCAffineFractions.of_presentation F (compare k _ w' c'')
  intro r
  obtain ⟨he,hs⟩ := right_exact a (b.hom ≫ p) wa c' r
  let E := GLCAffineReuse.isoOn e (D r)
  let B := GLCAffineReuse.isoOn b (D r)
  have formula (x : (tilde M).val.obj (op (D r))) :
      B (a.val.app (op (D r)) x) = d.val.app (op (D r)) (E x) := by
    have z : a ≫ b.hom = e.hom ≫ d := by simp [a]
    exact congrArg (fun m : tilde M ⟶ P => m.val.app (op (D r)) x) z
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := B.surjective y
    change (b.hom ≫ p).val.app (op (D r)) z = 0 ↔ _
    refine (he z).trans ⟨?_,?_⟩
    · rintro ⟨x,rfl⟩
      exact ⟨E x,(formula x).symm⟩
    · rintro ⟨v,hv⟩
      obtain ⟨x,rfl⟩ := E.surjective v
      exact ⟨x,B.injective ((formula x).trans hv)⟩
  · intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨B x,hx⟩

open GLCAffineLocalFractions GLCAffineReuse GLCAffineFractions

/-- The denominator calculation for a sheaf is invariant under the
choice of associated-module coordinates. -/
theorem principal {F : (Spec (CommRingCat.of R)).Modules} (e : tilde M ≅ F) (r : R) :
    IsLocalizedModule (Submonoid.powers r) (res F (le_top : D r ≤ ⊤)) := by
  apply (localizes_basicOpen_iff e r).mp
  let a := LinearEquiv.ofBijective (numeratorMap M).hom (GLCAffineCartier.Full.numerator_bijective M)
  haveI := localized M r
  apply localized_of_square _ (Tilde.toOpen M (D r)).hom _
    a (LinearEquiv.refl _ _)
  apply LinearMap.ext
  intro x
  rfl

/-- The local model over each open may come from a different ambient
module. No compatibility of the chosen isomorphisms is required. -/
theorem of_local_models (F : (Spec (CommRingCat.of R)).Modules)
    {ι : Type u} (U : ι → Opens (PrimeSpectrum.Top R))
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i)
    (models : ∀ i, ∃ P : ModuleCat.{u} R, Nonempty ((tilde P).over (U i) ≅ F.over (U i))) :
    Fractions F := by
  apply of_cover F U hc
  intro i g hg r
  obtain ⟨P,⟨e⟩⟩ := models i
  have b := nested (tilde P)
    (fun t => of_localized _ _ _ (principal (Iso.refl (tilde P)) t)) g r
  exact clear_retract F e.hom e.inv e.inv_hom_id hg inf_le_left r ⟨b.lift,b.kill⟩

/-- The previously proved affine mapping property, bundled for coproducts. -/
def globalSections (R : Type u) [CommRing R] :
    (Spec (CommRingCat.of R)).Modules ⥤ ModuleCat.{u} R where
  obj F := Global F
  map p := globalMap p
  map_id _ := rfl
  map_comp _ _ := rfl

def adjunction (R : Type u) [CommRing R] : tildeFunctor R ⊣ globalSections R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := GLCAffineTildeHomEquiv.homEquiv
      homEquiv_naturality_right := fun a b => homEquiv_naturality a b
      homEquiv_naturality_left_symm := by
        intro A B F a b
        apply (GLCAffineTildeHomEquiv.homEquiv A F).injective
        erw [Equiv.apply_symm_apply, homEquiv_naturality_source, Equiv.apply_symm_apply] }

abbrev freeModule (R : Type u) [CommRing R] (I : Type u) :=
  ∐ fun _ : I => ModuleCat.of R R

set_option synthInstance.maxHeartbeats 90000
local notation "X₀" => Spec (CommRingCat.of R)
local notation "O₀" => Scheme.ringCatSheaf (Spec (CommRingCat.of R))

variable [(Opens.grothendieckTopology (Spec (CommRingCat.of R)).carrier).WEqualsLocallyBijective
    AddCommGrp.{u}]
  [(Opens.grothendieckTopology (Spec (CommRingCat.of R)).carrier).HasSheafCompose
    (forget₂ RingCat.{u} AddCommGrp.{u})]

/-- Mathlib's actual free sheaf on the affine site, including infinite rank. -/
def freeIso (I : Type u) : tilde (freeModule R I) ≅ SheafOfModules.free (R := O₀) I := by
  letI := (adjunction R).isLeftAdjoint
  exact PreservesCoproduct.iso (tildeFunctor R) (fun _ : I => ModuleCat.of R R) ≪≫
    Sigma.mapIso (fun _ => GLCAffineTildeUnit.sheafIso)

variable {F : (Spec (CommRingCat.of R)).Modules}

/-- A global presentation in Mathlib's sense is a sheaf cokernel,
by the two generator epimorphisms and the abelian category axioms. -/
def presentationColimit (A : F.Presentation) :
    IsColimit (CokernelCofork.ofπ A.generators.π
      (f := A.relations.π ≫ kernel.ι A.generators.π) (by rw [Category.assoc, kernel.condition, comp_zero])) := by
  refine CokernelCofork.IsColimit.ofπ' A.generators.π _ ?_
  intro G t ht
  have z : kernel.ι A.generators.π ≫ t = 0 := by
    rw [← cancel_epi A.relations.π, comp_zero, ← Category.assoc]
    exact ht
  exact ⟨Abelian.epiDesc _ t z, Abelian.comp_epiDesc _ t z⟩

theorem presentation_sections (A : F.Presentation) :
    GLCAffineFractions.Fractions F ∧ ∀ r : R,
    Function.Exact ((A.relations.π ≫ kernel.ι A.generators.π).val.app (op (D r)))
      (A.generators.π.val.app (op (D r))) ∧
      Function.Surjective (A.generators.π.val.app (op (D r))) :=
  framed (freeIso A.relations.I) (freeIso A.generators.I)
    _ _ (by rw [Category.assoc, kernel.condition, comp_zero]) (presentationColimit A)

/-- Use a different presentation on each member of a cover. Its
terms may come from the ambient affine even when the sheaf itself was
initially specified only by local models. -/
theorem of_presentations {ι : Type u} (U : ι → Opens (PrimeSpectrum.Top R))
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i)
    (models : ∀ i, ∃ G : (X₀).Modules,
      Nonempty G.Presentation ∧ Nonempty (G.over (U i) ≅ F.over (U i))) :
    GLCAffineFractions.Fractions F := by
  apply of_local_models F U hc
  intro i
  obtain ⟨G,⟨A⟩,⟨e⟩⟩ := models i
  obtain ⟨M,⟨h⟩⟩ := GLCAffineFractions.iff_presented G |>.mp (presentation_sections A).1
  let T := SheafOfModules.pushforward (F := Over.forget (U i))
    (J := (Opens.grothendieckTopology (X₀).carrier).over (U i))
    (K := Opens.grothendieckTopology (X₀).carrier) (R := O₀) (𝟙 _)
  exact ⟨M,⟨T.mapIso h ≪≫ e⟩⟩

/-- Restrict a given morphism to the slice of an open. -/
abbrev overMap {A B : (X₀).Modules} (t : A ⟶ B) (U : Opens (PrimeSpectrum.Top R)) :
    A.over U ⟶ B.over U :=
  (SheafOfModules.pushforward (F := Over.forget U)
    (J := (Opens.grothendieckTopology (X₀).carrier).over U)
    (K := Opens.grothendieckTopology (X₀).carrier) (R := O₀) (𝟙 _)).map t

/-- Discharge the earlier principal section obligation on actual
restrictions of a presentation on the affine site. -/
theorem presentedAt_restrict (A : F.Presentation) (U : Opens (PrimeSpectrum.Top R))
    (r : R) (h : D r ≤ U) :
    GLCAffineLocalFractions.PresentedAt F
      (overMap (A.relations.π ≫ kernel.ι A.generators.π) U)
      (overMap A.generators.π U) h :=
  (presentation_sections A).2 r

end
end GLCAffineCokernel

/-!
# From a site presentation to the canonical affine model

Restrict from the slice at U to any affine open immersion landing in U.
Its image-open functor and inverse ring maps give a left adjoint, hence
preserve the arbitrary coproducts and cokernel in a presentation. Apply
the affine calculation there, then read the result back on image opens.
The principal refinement and gluing in `of_cover` give the forward
implication of the affine criterion (Stacks Project, Tags 01BD and 01I7).
-/

namespace GLCAffineSlice
open CategoryTheory.Limits GLCSchemeModulePullback
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 650
set_option quotPrecheck false

section Immersion
variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  {U : Y.Opens} (h : j.opensRange ≤ U)
local notation "JX" => Opens.grothendieckTopology X
local notation "KY" => Opens.grothendieckTopology Y
local notation "O" => Y.ringCatSheaf.over U

/-- The smaller affine chart is only required to land inside U. -/
def image : X.Opens ⥤ Over U where
  obj V := Over.mk (homOfLE ((show j ''ᵁ V ≤ j.opensRange from Set.image_subset_range _ _).trans h))
  map i := Over.homMk (j.opensFunctor.map i) (Subsingleton.elim _ _)

instance imageFull : (image j h).Full where
  map_surjective := by
    intro V W i
    exact ⟨homOfLE ((Scheme.Hom.image_le_image_iff j V W).mp i.left.le), Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

instance imageFaithful : (image j h).Faithful where
  map_injective := fun _ => Subsingleton.elim _ _

instance imageContinuous :
    (image j h).IsContinuous JX ((KY).over U) := by
  apply Functor.isContinuous_of_coverPreserving
  · apply compatiblePreservingOfDownwardsClosed
    intro V W i
    refine ⟨j ⁻¹ᵁ W.left, Over.isoMk (eqToIso ?_) (Subsingleton.elim _ _)⟩
    exact Opens.ext (Set.image_preimage_eq_of_subset (fun x hx => Set.image_subset_range j.base V.1 (i.left.le hx)))
  · constructor
    intro V S hS
    rw [GrothendieckTopology.mem_over_iff]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨T,i,hi,ht⟩ := hS x hx
    exact ⟨_, j.opensFunctor.map i,
      ⟨_, (image j h).map i, 𝟙 _, ⟨_, i, 𝟙 _, hi, rfl⟩, rfl⟩,
      Set.mem_image_of_mem j.base ht⟩

def onRings : X.ringCatSheaf ⟶
    ((image j h).sheafPushforwardContinuous RingCat JX ((KY).over U)).obj O :=
  ⟨whiskerRight (show X.presheaf ⟶ j.opensFunctor.op ⋙ Y.presheaf from
    { app := fun V => (j.appIso V.unop).inv
      naturality := fun _ _ i => j.appIso_inv_naturality i }) (forget₂ CommRingCat RingCat)⟩

abbrev restrict : SheafOfModules.{u} O ⥤ X.Modules :=
  SheafOfModules.pushforward (onRings j h)

abbrev direct (j : X ⟶ Y) (U : Y.Opens) :
    X.Modules ⥤ SheafOfModules.{u} (Y.ringCatSheaf.over U) :=
  push j ⋙ SheafOfModules.pushforward (F := Over.forget U)
    (J := (Opens.grothendieckTopology Y).over U)
    (K := Opens.grothendieckTopology Y) (R := Y.ringCatSheaf) (𝟙 _)

private def cut (V : Over U) : (image j h).obj (j ⁻¹ᵁ V.left) ⟶ V :=
  Over.homMk (homOfLE (Set.image_preimage_subset j.base V.left.1)) (Subsingleton.elim _ _)

def toDirect (P : SheafOfModules.{u} O) : P ⟶
    (direct j U).obj ((restrict j h).obj P) := by
  let Q := (direct j U).obj ((restrict j h).obj P)
  let r (V : Over U) : P.val.obj (op V) ⟶ Q.val.obj (op V) :=
    ModuleCat.ofHom (X := P.val.obj (op V)) (Y := Q.val.obj (op V))
      (show P.val.obj (op V) →ₗ[_] Q.val.obj (op V) from {
      toFun := fun x => P.val.map (cut j h V).op x
      map_add' := fun x y => map_add (P.val.map (cut j h V).op).hom x y
      map_smul' := by
        intro a x
        have ha := P.val.map_smul (cut j h V).op a x
        have hr := CategoryTheory.congr_fun (j.app_appIso_inv V.left) a
        exact ha.trans (congrArg (fun t : Γ(Y, j ''ᵁ j ⁻¹ᵁ V.left) =>
          t • P.val.map (cut j h V).op x) hr.symm) })
  refine ⟨{ app := fun V => r V.unop, naturality := ?_ }⟩
  intro V W i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let l := (image j h).op.map ((Opens.map j.base).op.map i.unop.left.op)
  have eq : i ≫ (cut j h W.unop).op = (cut j h V.unop).op ≫ l := by
    apply Quiver.Hom.unop_inj
    exact Over.OverMorphism.ext (Subsingleton.elim _ _)
  have e := P.val.congr_map_apply eq x
  simp only [PresheafOfModules.map_comp] at e
  exact e

def fromImage (G : X.Modules) :
    (restrict j h).obj ((direct j U).obj G) ⟶ G := by
  let P := (restrict j h).obj ((direct j U).obj G)
  let i (V : X.Opens) := (eqToHom (j.preimage_image_eq V).symm).op
  let r (V : X.Opens) : P.val.obj (op V) ⟶ G.val.obj (op V) :=
    ModuleCat.ofHom (X := P.val.obj (op V)) (Y := G.val.obj (op V))
      (show P.val.obj (op V) →ₗ[_] G.val.obj (op V) from {
      toFun := fun x => G.val.map (i V) x
      map_add' := fun x y => map_add (G.val.map (i V)).hom x y
      map_smul' := by
        intro a x
        have ha := G.val.map_smul (i V) (j.app (j ''ᵁ V) ((j.appIso V).inv a)) x
        have hr := CategoryTheory.congr_fun (j.appIso_hom V) ((j.appIso V).inv a)
        have hh : (j.appIso V).hom ((j.appIso V).inv a) = a :=
          CategoryTheory.congr_fun (j.appIso V).inv_hom_id a
        exact ha.trans (congrArg (fun t : Γ(X, V) => t • G.val.map (i V) x)
          (hr.symm.trans hh)) })
  refine ⟨{ app := fun V => r V.unop, naturality := ?_ }⟩
  intro V W a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let l := (Opens.map j.base).op.map (j.opensFunctor.op.map a)
  have eq : l ≫ i W.unop = i V.unop ≫ a := Subsingleton.elim _ _
  have e := G.val.congr_map_apply eq x
  simp only [PresheafOfModules.map_comp] at e
  exact e

def imageAdjunction : restrict j h ⊣ direct j U := by
  refine Adjunction.mkOfUnitCounit {
    unit := { app := toDirect j h, naturality := ?_ }
    counit := { app := fromImage j h, naturality := ?_ }
    left_triangle := ?_
    right_triangle := ?_ }
  · intro P Q a
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun k => k x) (a.val.naturality (cut j h V.unop).op).symm
  · intro P Q a
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun k => k x) (a.val.naturality (eqToHom (j.preimage_image_eq V.unop).symm).op).symm
  · apply NatTrans.ext
    funext P
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let i := (cut j h ((image j h).obj V.unop)).op
    let k := (image j h).op.map (eqToHom (j.preimage_image_eq V.unop).symm).op
    have eq : i ≫ k = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      exact Over.OverMorphism.ext (Subsingleton.elim _ _)
    have e := P.val.congr_map_apply eq x
    simp only [PresheafOfModules.map_comp, PresheafOfModules.map_id] at e
    exact e
  · apply NatTrans.ext
    funext G
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let i := (Opens.map j.base).op.map (cut j h V.unop).left.op
    let k := (eqToHom (j.preimage_image_eq (j ⁻¹ᵁ V.unop.left)).symm).op
    have eq : i ≫ k = 𝟙 _ := Subsingleton.elim _ _
    have e := G.val.congr_map_apply eq x
    simp only [PresheafOfModules.map_comp, PresheafOfModules.map_id] at e
    exact e

private theorem iso_of_bijective {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {A B : SheafOfModules.{u} R} (a : A ⟶ B)
    (b : ∀ V, Function.Bijective (a.val.app V)) : IsIso a :=
  ((SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V => (LinearEquiv.ofBijective
      (a.val.app V).hom (b V)).toModuleIso) (fun _ _ i => a.val.naturality i))).isIso_hom

/-- When U is the whole image, the same restriction is the equivalence
of module sheaves on the slice with those on the open subscheme. -/
def sliceEquivalence (e : U ≤ j.opensRange) : SheafOfModules.{u} O ≌ X.Modules := by
  haveI a : ∀ P, IsIso ((imageAdjunction j h).unit.app P) := by
    intro P
    apply iso_of_bijective
    intro V
    have w : V.unop.left ≤ j ''ᵁ j ⁻¹ᵁ V.unop.left := by
      rw [j.image_preimage_eq_opensRange_inter]
      exact le_inf (V.unop.hom.le.trans e) le_rfl
    let k : V.unop ⟶ (image j h).obj (j ⁻¹ᵁ V.unop.left) :=
      Over.homMk (homOfLE w) (Subsingleton.elim _ _)
    haveI : IsIso (cut j h V.unop) := ⟨k,
      Over.OverMorphism.ext (Subsingleton.elim _ _),
      Over.OverMorphism.ext (Subsingleton.elim _ _)⟩
    exact ConcreteCategory.bijective_of_isIso (P.val.presheaf.map (cut j h V.unop).op)
  haveI b : ∀ G, IsIso ((imageAdjunction j h).counit.app G) := by
    intro G
    apply iso_of_bijective
    intro V
    exact ConcreteCategory.bijective_of_isIso
      (G.val.presheaf.map (eqToHom (j.preimage_image_eq V.unop).symm).op)
  exact (imageAdjunction j h).toEquivalence

/-- The structure sheaf generator restricts by the inverse of the open immersion's
ring comparison on each image open. -/
def unitIso : SheafOfModules.unit X.ringCatSheaf ≅
    (restrict j h).obj (SheafOfModules.unit O) := by
  let A := SheafOfModules.unit X.ringCatSheaf
  let B := (restrict j h).obj (SheafOfModules.unit O)
  let f (V : X.Opensᵒᵖ) : A.val.obj V →ₗ[X.ringCatSheaf.val.obj V] B.val.obj V :=
    { toFun := fun x => (j.appIso V.unop).inv x
      map_add' := fun x y => map_add (j.appIso V.unop).inv.hom x y
      map_smul' := fun x y => map_mul (j.appIso V.unop).inv.hom x y }
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V => (LinearEquiv.ofBijective (f V)
      (ConcreteCategory.bijective_of_isIso (j.appIso V.unop).inv)).toModuleIso) ?_)
  intro V W i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact CategoryTheory.congr_fun (j.appIso_inv_naturality i) x

instance restrictZero : (restrict j h).PreservesZeroMorphisms :=
  ⟨fun _ _ => rfl⟩

variable [((Opens.grothendieckTopology Y).over U).WEqualsLocallyBijective AddCommGrp.{u}]
  [((Opens.grothendieckTopology Y).over U).HasSheafCompose
    (forget₂ RingCat.{u} AddCommGrp.{u})]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrp.{u}]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ RingCat.{u} AddCommGrp.{u})]

def freeTransport (I : Type u) : SheafOfModules.free (R := X.ringCatSheaf) I ≅
    (restrict j h).obj (SheafOfModules.free (R := O) I) := by
  letI := (imageAdjunction j h).isLeftAdjoint
  exact Sigma.mapIso (fun _ => unitIso j h) ≪≫
    (PreservesCoproduct.iso (restrict j h) (fun _ : I => SheafOfModules.unit O)).symm

private def epiColimit {C : Type (u+1)} [Category.{u} C] [Abelian C]
    {M N P : C} (p : N ⟶ P) [Epi p] (d : M ⟶ kernel p) [Epi d] :
    IsColimit (CokernelCofork.ofπ p (f := d ≫ kernel.ι p)
      (by rw [Category.assoc, kernel.condition, comp_zero])) := by
  refine CokernelCofork.IsColimit.ofπ' p _ ?_
  intro G t ht
  have z : kernel.ι p ≫ t = 0 := by
    rw [← cancel_epi d, comp_zero, ← Category.assoc]
    exact ht
  exact ⟨Abelian.epiDesc _ t z, Abelian.comp_epiDesc _ t z⟩

variable {P : SheafOfModules.{u} (Y.ringCatSheaf.over U)}

abbrev cofork (A : P.Presentation) :=
  CokernelCofork.ofπ A.generators.π
    (f := A.relations.π ≫ kernel.ι A.generators.π)
    (by rw [Category.assoc, kernel.condition, comp_zero])

/-- This presentation is on the slice itself. -/
def sliceColimit (A : P.Presentation) : IsColimit (cofork A) :=
  epiColimit A.generators.π A.relations.π

/-- Preservation of the actual slice cokernel. -/
def transportColimit (A : P.Presentation) :
    IsColimit ((cofork A).map (restrict j h)) := by
  letI := (imageAdjunction j h).isLeftAdjoint
  exact CokernelCofork.mapIsColimit _ (sliceColimit A) (restrict j h)

end Immersion

section Affine
open GLCAffineCokernel GLCAffineFractions GLCAffineLocalFractions
local notation "D" => PrimeSpectrum.basicOpen
variable {S : Type u} [CommRing S] {Y : Scheme.{u}}
  (j : Spec (CommRingCat.of S) ⟶ Y) [IsOpenImmersion j]
  {U : Y.Opens} (h : j.opensRange ≤ U)
  [((Opens.grothendieckTopology Y).over U).WEqualsLocallyBijective AddCommGrp.{u}]
  [((Opens.grothendieckTopology Y).over U).HasSheafCompose
    (forget₂ RingCat.{u} AddCommGrp.{u})]
  {P : SheafOfModules.{u} (Y.ringCatSheaf.over U)}

attribute [local instance] Types.instFunLike Types.instConcreteCategory
set_option synthInstance.maxHeartbeats 300000

set_option maxHeartbeats 1500000
/-- On an affine open inside a slice with a presentation, the actual
generator and relation maps are right exact on every principal open. -/
theorem sections (A : P.Presentation) :
    Fractions ((restrict j h).obj P) ∧ ∀ r : S,
    Function.Exact (((restrict j h).map
      (A.relations.π ≫ kernel.ι A.generators.π)).val.app (op (D r)))
      (((restrict j h).map A.generators.π).val.app (op (D r))) ∧
      Function.Surjective (((restrict j h).map A.generators.π).val.app (op (D r))) :=
  framed (freeIso A.relations.I ≪≫ freeTransport j h A.relations.I)
    (freeIso A.generators.I ≪≫ freeTransport j h A.generators.I)
    _ _ ((cofork A).map_condition (restrict j h))
    (transportColimit j h A)

end Affine

section Scalars
open GLCAffineReuse GLCAffineCokernel GLCAffineFractions GLCAffineLocalFractions
local notation "D" => PrimeSpectrum.basicOpen
variable {R S : Type u} [CommRing R] [CommRing S]
  (F : (Spec (CommRingCat.of R)).Modules) (φ : R →+* S)
local notation "ι" => Spec.map (CommRingCat.ofHom φ)

variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]

private theorem scalar (V : (Spec (CommRingCat.of S)).Opens) (r : R) :
    ((ι).appIso V).inv (StructureSheaf.toOpen S V (φ r)) =
      StructureSheaf.toOpen R ((ι) ''ᵁ V) r := by
  let j := ι
  let W := j ''ᵁ V
  have e : j.app W (StructureSheaf.toOpen R W r) =
      StructureSheaf.toOpen S (j ⁻¹ᵁ W) (φ r) := by
    apply Subtype.ext
    funext q
    exact Localization.localRingHom_to_map (q.1.asIdeal.comap φ) q.1.asIdeal φ rfl r
  apply (ConcreteCategory.bijective_of_isIso (j.appIso V).hom).injective
  refine (CategoryTheory.congr_fun (j.appIso V).inv_hom_id _).trans ?_
  rw [j.appIso_hom, ConcreteCategory.comp_apply, e]
  exact (CategoryTheory.congr_fun (StructureSheaf.toOpen_res S _ _
    (eqToHom (j.preimage_image_eq V).symm)) (φ r)).symm

/-- Transport denominator clearing back to the original ring, retaining
the actual restriction maps on the image opens. -/
theorem clear_image {U : (Spec (CommRingCat.of R)).Opens} (h : (ι).opensRange ≤ U)
    (r : R) (a : Fractions ((restrict (ι) h).obj (F.over U))) :
    ClearOn F ((ι).image_le_image_of_le (le_top : D (φ r) ≤ ⊤)) r := by
  let G := (restrict (ι) h).obj (F.over U)
  have b := of_localized G _ _ (principal (presentation G a) (φ r))
  have m (V : (Spec (CommRingCat.of S)).Opens) (s : moduleOn G V) (n : ℕ) :
      φ r ^ n • s = (r ^ n • (show moduleOn F ((ι) ''ᵁ V) from s) : moduleOn F ((ι) ''ᵁ V)) := by
    rw [← map_pow]
    exact congrArg (fun t : Γ(Spec (CommRingCat.of R), (ι) ''ᵁ V) =>
      t • (show F.val.obj (op ((ι) ''ᵁ V)) from s)) (scalar φ V (r ^ n))
  constructor
  · intro s
    obtain ⟨n,x,e⟩ := b.lift s
    exact ⟨n,x,e.trans (m _ s n)⟩
  · intro x hx
    obtain ⟨n,e⟩ := b.kill x hx
    exact ⟨n,(m _ x n).symm.trans e⟩

end Scalars

section Recognition
open GLCAffineFractions GLCAffineLocalFractions
local notation "D" => PrimeSpectrum.basicOpen
variable {R : Type u} [CommRing R] (F : (Spec (CommRingCat.of R)).Modules)
local notation "O" => Opens (PrimeSpectrum.Top R)

abbrev chart (g : R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))

theorem chart_range (g : R) : (chart g).opensRange = D g :=
  Opens.ext (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g)

private theorem changeOpen {V W V' W' : O} {r : R}
    (e : V = V') (d : W = W') (i : V ≤ W) (k : V' ≤ W') (t : ClearOn F i r) :
    ClearOn F k r := by
  subst V' W'
  exact t

attribute [local instance] Types.instFunLike Types.instConcreteCategory
set_option synthInstance.maxHeartbeats 300000

theorem clear_slice {U : O} (A : (F.over U).Presentation) (g : R) (hg : D g ≤ U) (r : R) :
    Clear F (D g) r := by
  let a := algebraMap R (Localization.Away g)
  have h : (chart g).opensRange ≤ U := (chart_range g).le.trans hg
  have k := clear_image F a h r (sections (chart g) h A).1
  have v : (chart g) ''ᵁ D (a r) = D g ⊓ D r :=
    ((chart g).image_preimage_eq_opensRange_inter (D r)).trans
      (congrArg (· ⊓ D r) (chart_range g))
  exact changeOpen F v ((chart g).image_top_eq_opensRange.trans (chart_range g)) _ _ k

/-- Mathlib's site cover is refined by basic opens. No presentation
on the ambient affine or separate section hypothesis is needed. -/
theorem fractions [h : F.IsQuasicoherent] : Fractions F := by
  let q := h.nonempty_quasicoherentData.some
  apply of_cover F q.X
  · intro x
    obtain ⟨V, _, ⟨i, ⟨f⟩⟩, hx⟩ := q.coversTop ⊤ x trivial
    exact ⟨i, leOfHom f hx⟩
  exact fun i => clear_slice F (q.presentation i)

theorem eval_isIso [F.IsQuasicoherent] : IsIso (GLCAffineReuse.evalGlobal F) :=
  (presentation F (fractions F)).isIso_hom

end Recognition

end
end GLCAffineSlice
