import GLCAmitsurEffaceIso
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! An integral cover without even a linear retraction. -/
open CategoryTheory Simplicial
namespace GLCAmitsurEfface
open GLCAmitsurWord GLCAmitsurWord.Word
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}

open scoped TensorProduct

theorem prod_flat (R S : Type u) [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    [Module.Flat A R] [Module.Flat A S] : Module.Flat A (R × S) := by
  apply Module.Flat.iff_rTensor_injective.mpr
  intro I hI x y e
  have h {T : Type u} [AddCommGroup T] [Module A T] [Module.Flat A T]
      (f : R × S →ₗ[A] T) : f.lTensor I x = f.lTensor I y := by
    apply Module.Flat.iff_rTensor_injective.mp (inferInstance : Module.Flat A T) hI
    have z := congrArg (f.lTensor A) e
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (f.lTensor A),
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor] at z
    exact z
  let a := LinearMap.inl A R S
  let b := LinearMap.inr A R S
  let r := LinearMap.fst A R S
  let s := LinearMap.snd A R S
  have he : a.comp r + b.comp s = LinearMap.id := by
    ext z <;> simp [a,b,r,s]
  have u (w : I ⊗[A] (R × S)) :
      a.lTensor I (r.lTensor I w) + b.lTensor I (s.lTensor I w) = w := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (b.lTensor I),
      ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ← LinearMap.add_apply,
      ← LinearMap.lTensor_add,he,LinearMap.lTensor_id]
    rfl
  exact (u x).symm.trans (by rw [h r,h s,u])

abbrev two := Localization.Away (2 : ℤ)
abbrev three := Localization.Away (3 : ℤ)
abbrev cover := two × three

section
attribute [local instance 2000] Algebra.toModule

theorem integral_flat : Module.FaithfullyFlat ℤ cover := by
  haveI : Module.Flat ℤ two := IsLocalization.flat two (Submonoid.powers (2:ℤ))
  haveI : Module.Flat ℤ three := IsLocalization.flat three (Submonoid.powers (3:ℤ))
  refine (Module.faithfullyFlat_iff _ _).mpr ⟨prod_flat (A := ℤ) two three,?_⟩
  intro I hm h
  have ht : Ideal.map (algebraMap ℤ cover) I = ⊤ := by
    rw [Ideal.smul_top_eq_map] at h
    apply (Ideal.eq_top_iff_one _).mpr
    exact (congrArg (fun N : Submodule ℤ cover => (1:cover) ∈ N) h).mpr Submodule.mem_top
  have belongs (d : ℤ) (π : cover →+* Localization.Away d) : d ∈ I := by
    classical
    apply Classical.byContradiction
    intro hn
    have e : π.comp (algebraMap ℤ cover) = algebraMap ℤ (Localization.Away d) :=
      Subsingleton.elim _ _
    refine (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers d)
      (Localization.Away d) I).mpr ?_ (by rw [←e,←Ideal.map_map,ht,Ideal.map_top])
    apply Set.disjoint_left.mpr
    intro x hx hi
    obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff x d).mp hx
    exact hn (hm.isPrime.mem_of_pow_mem n hi)
  have z := I.sub_mem (belongs 3 (RingHom.snd two three)) (belongs 2 (RingHom.fst two three))
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by norm_num at z; exact z))

theorem kills_away (d : ℤ) (hd : 1 < d.natAbs)
    (φ : Localization.Away d →ₗ[ℤ] ℤ) (x : Localization.Away d) : φ x = 0 := by
  let n := (φ x).natAbs
  obtain ⟨y,hy⟩ := (show algebraMap ℤ (Localization.Away d) d ^ n ∣ x from
    (IsLocalization.Away.algebraMap_pow_isUnit
    (S := Localization.Away d) d n).dvd)
  have he : x = (d^n) • y := by
    rw [← Int.cast_smul_eq_zsmul (Localization.Away d),smul_eq_mul, Int.cast_pow]
    rw [show algebraMap ℤ (Localization.Away d) d = (d : Localization.Away d) from
      by simp] at hy
    exact hy
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := d^n)
  · refine ⟨φ y,?_⟩
    calc
      φ x = φ ((d^n) • y) := congrArg φ he
      _ = _ := by rw [map_zsmul];rfl
  · rw [Int.natAbs_pow]; exact Nat.lt_pow_self hd

theorem integral_dual (ε : cover →ₗ[ℤ] ℤ) : ε = 0 := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  have e : (x,y) = LinearMap.inl ℤ two three x + LinearMap.inr ℤ two three y := by simp
  have hx := kills_away 2 (by decide) (ε.comp (LinearMap.inl ℤ two three)) x
  have hy := kills_away 3 (by decide) (ε.comp (LinearMap.inr ℤ two three)) y
  change ε (x,y) = 0
  rw [e,map_add]
  exact (congrArg₂ (· + ·) hx hy).trans (zero_add _)

theorem no_functional : ¬ ∃ ε : cover →ₗ[ℤ] ℤ, ε 1 = 1 := by
  rintro ⟨ε,hε⟩
  rw [integral_dual ε] at hε
  exact zero_ne_one hε

theorem integral_comparison {M T : Complex ℤ}
    (p : ∀ m, @Module.Projective ℤ _ (M.X m) _ (M.X m).isModule) (N : ℕ)
    (b : ∀ m, N < m → Limits.IsZero (M.X m)) :
    QuasiIso (inclusion M T cover) := by
  letI := integral_flat
  exact word_quasiIso p N b

end

/-- The complex ℤ --2→ ℤ, in degrees 0 and 1. -/
abbrev block (m : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ (Fin (if m < 2 then 1 else 0) → ℤ)

def double : block 0 ⟶ block 1 := (2:ℤ) • 𝟙 (block 0)

def differential : ∀ n, block n ⟶ block (n+1)
  | 0 => double
  | _+1 => 0

def disk : Complex ℤ := CochainComplex.of block differential
  (by intro n; exact Limits.comp_zero)

theorem disk_bounded (m : ℕ) (hm : 1 < m) : Limits.IsZero (disk.X m) := by
  change Limits.IsZero (block m)
  unfold block
  rw [if_neg (by omega)]
  apply (Limits.IsZero.iff_id_eq_zero _).mpr
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

theorem disk_projective (m : ℕ) :
    @Module.Projective ℤ _ (disk.X m) _ (disk.X m).isModule :=
  inferInstanceAs (Module.Projective ℤ (Fin (if m < 2 then 1 else 0) → ℤ))

theorem integral_disk : QuasiIso (inclusion disk disk cover) :=
  integral_comparison disk_projective 1 disk_bounded

def generator : Entries disk disk
  | 0, 1 => 𝟙 (block 0)
  | _, _ => 0

def odd_class : strictPart disk disk 1 := ⟨generator, by
  intro m n he
  cases m with
  | succ => rfl
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => omega
      | succ => rfl⟩

theorem odd_closed : strictStep disk disk 1 odd_class = 0 := by
  apply Subtype.ext
  funext m n
  by_cases hn : 1 < n
  · exact (disk_bounded n hn).eq_of_tgt _ _
  · exact (strictStep disk disk 1 odd_class).property m n (by omega)

theorem odd_survives : ¬ ∃ y : (productHom cover disk disk).X 0,
    (productHom cover disk disk).d 0 1 y =
    (inclusion disk disk cover).f 1 odd_class := by
  rintro ⟨y,h⟩
  letI := integral_flat
  obtain ⟨b,hb⟩ := lifts_boundary (inclusion disk disk cover)
    (word_lifts disk_projective 1 disk_bounded) word_injective 0 y odd_class h
  rw [show (strictHom disk disk).d 0 (0+1) =
    ModuleCat.ofHom (strictStep disk disk 0) from CochainComplex.of_d _ _ _ _] at hb
  change strictPart disk disk 0 at b
  have eq := congrArg (fun z : strictPart disk disk 1 => z.val 0 1) hb
  change b.val 0 0 ≫ disk.d 0 1 + -(disk.d 0 1 ≫ b.val 1 1) = 𝟙 (block 0) at eq
  rw [show disk.d 0 1 = double from CochainComplex.of_d block differential _ 0] at eq
  let v : block 0 := fun _ => (1:ℤ)
  let u : Fin 1 := 0
  have ev := congrArg (fun a : block 0 ⟶ block 1 => (a.hom v) u) eq
  change (2:ℤ) • (b.val 0 0).hom v u + -((b.val 1 1).hom ((2:ℤ) • v) u) = 1 at ev
  rw [map_zsmul,Pi.smul_apply, zsmul_eq_mul,zsmul_eq_mul] at ev
  have parity (a b : ℤ) : 2*a + -(2*b) ≠ 1 := by omega
  exact parity ((b.val 0 0).hom v u) ((b.val 1 1).hom v u) ev

end
end GLCAmitsurEfface
