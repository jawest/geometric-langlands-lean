import GLCAmitsurTotal

/-! The augmentation into the actual nonaugmented Amitsur total. -/
open CategoryTheory CategoryTheory.Limits
open GLCAmitsurAllDegrees
namespace GLCAmitsurAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {M N : ModuleCat.{u} A}
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

/-- The Amitsur row starts with one tensor factor in degree zero. -/
def row (M : ModuleCat.{u} A) : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun p => term A B M (p+1))
    (fun p => ModuleCat.ofHom (δ A B M (p+1)))
    (fun p => ModuleCat.hom_ext (δ_square A B M (p+1)))

theorem row_d (M : ModuleCat.{u} A) (p : ℕ) :
    (row A B M).d p (p+1) = ModuleCat.ofHom (δ A B M (p+1)) :=
  CochainComplex.of_d _ _ _ _

def rowMap (f : M ⟶ N) : row A B M ⟶ row A B N where
  f p := ModuleCat.ofHom (termMap A B f (p+1))
  comm' p q h := by
    change p+1=q at h
    subst q
    rw [row_d, row_d]
    exact ModuleCat.hom_ext (δ_natural A B f (p+1))

def rowFunctor : ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℕ where
  obj M := row A B M
  map f := rowMap A B f
  map_id M := by
    apply HomologicalComplex.hom_ext
    intro p
    exact ModuleCat.hom_ext (termMap_id A B (p+1))
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro p
    exact ModuleCat.hom_ext (termMap_comp A B f g (p+1))

instance row_additive : (rowFunctor A B).Additive where
  map_add := by
    intro M N f g
    apply HomologicalComplex.hom_ext
    intro p
    exact ModuleCat.hom_ext (GLCAmitsurTotal.termMap_add A B f g (p+1))

variable (C : CochainComplex (ModuleCat.{u} A) ℕ)

def bicomplex : HomologicalComplex₂ (ModuleCat.{u} A) up up :=
  HomologicalComplex₂.flip (((rowFunctor A B).mapHomologicalComplex up).obj C)

abbrev total := (bicomplex A B C).total up

theorem horizontal (p q : ℕ) :
    ((bicomplex A B C).d p (p+1)).f q =
      ModuleCat.ofHom (δ A B (C.X q) (p+1)) := row_d A B (C.X q) p

theorem vertical (p q : ℕ) :
    ((bicomplex A B C).X p).d q (q+1) =
      ModuleCat.ofHom (termMap A B (C.d q (q+1)) (p+1)) := rfl

theorem d_read (p q n : ℕ) (e : p+q=n) :
    (bicomplex A B C).ιTotal up p q n e ≫ (total A B C).d n (n+1) =
    ModuleCat.ofHom (δ A B (C.X q) (p+1)) ≫
      (bicomplex A B C).ιTotal up (p+1) q (n+1) (by change p+1+q=n+1; omega) +
    ((-1 : ℤˣ)^p) • (ModuleCat.ofHom (termMap A B (C.d q (q+1)) (p+1)) ≫
      (bicomplex A B C).ιTotal up p (q+1) (n+1) (by change p+(q+1)=n+1; omega)) := by
  subst n
  change _ ≫ ((bicomplex A B C).D₁ up (p+q) (p+q+1) +
    (bicomplex A B C).D₂ up (p+q) (p+q+1)) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show (up).Rel p (p+1) from rfl) q _
      (by change p+1+q=p+q+1; omega),
    HomologicalComplex₂.d₂_eq (bicomplex A B C) up p
      (show (up).Rel q (q+1) from rfl) (p+q+1) (by change p+(q+1)=p+q+1; omega),
    horizontal, vertical]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ)^p) • _ = _
  rw [one_smul]

/-- The degree-zero-column inclusion of the original complex, via its unit. -/
def augmentation : C ⟶ total A B C where
  f n := ModuleCat.ofHom (δ A B (C.X n) 0) ≫
    (bicomplex A B C).ιTotal up 0 n n (Nat.zero_add n)
  comm' p q h := by
    change p+1=q at h
    subst q
    rw [Category.assoc, d_read]
    simp only [pow_zero, one_smul, Preadditive.comp_add, ← Category.assoc]
    have hzero : ModuleCat.ofHom (δ A B (C.X p) 0) ≫
        ModuleCat.ofHom (δ A B (C.X p) 1) = 0 :=
      ModuleCat.hom_ext (δ_square A B (C.X p) 0)
    rw [hzero, Limits.zero_comp, zero_add]
    congr 1

end
end GLCAmitsurAugmentation

namespace GLCAmitsurAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "K" => GLCAmitsurTotal.bicomplex A B C
local notation "T" => GLCAmitsurTotal.total A B C
local notation "L" => bicomplex A B C
local notation "U" => total A B C

def headIn (n : ℕ) : C.X n ⟶ (T).X n :=
  (K).ιTotal up 0 n n (Nat.zero_add n)

def headOut (n : ℕ) : (T).X n ⟶ C.X n :=
  (K).totalDesc (fun p q (e : p+q=n) => match p with
    | 0 => eqToHom (congrArg C.X (by omega : q=n))
    | _+1 => 0)

theorem head_split (n : ℕ) : headIn A B C n ≫ headOut A B C n = 𝟙 _ := by
  simp [headIn, headOut]
  rfl

def tailIn (n : ℕ) : (U).X n ⟶ (T).X (n+1) :=
  (L).totalDesc (fun p q (e : p+q=n) =>
    ((-1 : ℤˣ)^p) • (K).ιTotal up (p+1) q (n+1) (by change p+1+q=n+1; omega))

def tailOut (n : ℕ) : (T).X (n+1) ⟶ (U).X n :=
  (K).totalDesc (fun p q (e : p+q=n+1) => match p with
    | 0 => 0
    | p+1 => ((-1 : ℤˣ)^p) • (L).ιTotal up p q n (by change p+q=n; omega))

theorem ι_tailIn (p q n : ℕ) (e : p+q=n) :
    (L).ιTotal up p q n e ≫ tailIn A B C n =
      ((-1 : ℤˣ)^p) • (K).ιTotal up (p+1) q (n+1) (by change p+1+q=n+1; omega) := by
  simp [tailIn]

theorem ι_tailOut (p q n : ℕ) (e : p+1+q=n+1) :
    (K).ιTotal up (p+1) q (n+1) e ≫ tailOut A B C n =
      ((-1 : ℤˣ)^p) • (L).ιTotal up p q n (by change p+q=n; omega) := by
  simp [tailOut]

theorem tail_split (n : ℕ) : tailIn A B C n ≫ tailOut A B C n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  rw [← Category.assoc, ι_tailIn, Linear.units_smul_comp, ι_tailOut, smul_smul,
    ← pow_add]
  simp [pow_add, ← mul_pow]

theorem head_tail (n : ℕ) : headIn A B C (n+1) ≫ tailOut A B C n = 0 := by
  simp [headIn, tailOut]

theorem tail_head (n : ℕ) : tailIn A B C n ≫ headOut A B C (n+1) = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  rw [← Category.assoc, ι_tailIn, Linear.units_smul_comp]
  simp [headOut]

theorem split_succ (n : ℕ) :
    headOut A B C (n+1) ≫ headIn A B C (n+1) +
      tailOut A B C n ≫ tailIn A B C n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n+1 at e
  cases p with
  | zero =>
    have h : q=n+1 := by omega
    subst q
    simp [Preadditive.comp_add, headIn, headOut, tailOut]
  | succ p =>
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ι_tailOut,
      Linear.units_smul_comp, ι_tailIn, smul_smul]
    simp [headOut, ← mul_pow]

theorem split_zero : headOut A B C 0 ≫ headIn A B C 0 = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=0 at e
  obtain rfl : p=0 := by omega
  obtain rfl : q=0 := by omega
  simp [headIn, headOut]

end
end GLCAmitsurAugmentation

namespace GLCAmitsurAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "K" => GLCAmitsurTotal.bicomplex A B C
local notation "T" => GLCAmitsurTotal.total A B C
local notation "L" => bicomplex A B C
local notation "U" => total A B C
local notation "F" => augmentation A B C

theorem augmented_d_read (p q n : ℕ) (e : p+q=n) :
    (K).ιTotal up p q n e ≫ (T).d n (n+1) =
    ModuleCat.ofHom (δ A B (C.X q) p) ≫
      (K).ιTotal up (p+1) q (n+1) (by change p+1+q=n+1; omega) +
    ((-1 : ℤˣ)^p) • (ModuleCat.ofHom (termMap A B (C.d q (q+1)) p) ≫
      (K).ιTotal up p (q+1) (n+1) (by change p+(q+1)=n+1; omega)) := by
  subst n
  exact GLCAmitsurTotal.d_read A B C p q

theorem head_d (n : ℕ) :
    headIn A B C n ≫ (T).d n (n+1) = (F).f n ≫ tailIn A B C n +
      C.d n (n+1) ≫ headIn A B C (n+1) := by
  unfold headIn
  rw [augmented_d_read]
  change _ = (ModuleCat.ofHom (δ A B (C.X n) 0) ≫ (L).ιTotal up 0 n n _) ≫ _ + _
  rw [Category.assoc, ι_tailIn, pow_zero, one_smul, one_smul]
  rfl

theorem tail_d (n : ℕ) :
    tailIn A B C n ≫ (T).d (n+1) (n+1+1) =
      -((U).d n (n+1) ≫ tailIn A B C (n+1)) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n at e
  rw [← Category.assoc, ι_tailIn, Linear.units_smul_comp, augmented_d_read,
    Preadditive.comp_neg, ← Category.assoc, d_read, Preadditive.add_comp,
    Linear.units_smul_comp]
  simp only [Category.assoc, ι_tailIn, Linear.comp_units_smul, smul_add, smul_smul,
    neg_add_rev, add_comm]
  rw [pow_succ (-1 : ℤˣ) p]
  simp only [mul_smul, Units.neg_smul, one_smul, neg_neg, smul_neg]

theorem out_d (n : ℕ) : (T).d n (n+1) ≫ headOut A B C (n+1) =
    headOut A B C n ≫ C.d n (n+1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n at e
  cases p with
  | zero =>
    have h : q=n := by omega
    subst q
    rw [← Category.assoc, augmented_d_read, Preadditive.add_comp,
      Linear.units_smul_comp]
    simp [headOut, Category.assoc]
    rfl
  | succ p =>
    rw [← Category.assoc, augmented_d_read, Preadditive.add_comp, Linear.units_smul_comp]
    simp [headOut, Category.assoc]

end
end GLCAmitsurAugmentation

namespace GLCAmitsurAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
variable (D E : CochainComplex (ModuleCat.{u} A) ℕ)

theorem next_eq (n : ℕ) : (up).next n = n+1 :=
  ComplexShape.next_eq' _ rfl

theorem prev_zero : (up).prev 0 = 0 :=
  ComplexShape.prev_eq_self' _ 0 (by intro i; change ¬ i+1=0; omega)

theorem prev_succ (n : ℕ) : (up).prev (n+1) = n :=
  ComplexShape.prev_eq' _ rfl

theorem apply_comp_eq {X Y Z : ModuleCat.{u} A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (e : f ≫ g = h) (x : X) : g (f x) = h x :=
  CategoryTheory.congr_fun e x

theorem apply_comp_eq_comp {X Y Y' Z : ModuleCat.{u} A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (e : f ≫ g = f' ≫ g') (x : X) :
    g (f x) = g' (f' x) :=
  CategoryTheory.congr_fun e x

theorem apply_comp_id {X Y : ModuleCat.{u} A} {f : X ⟶ Y} {g : Y ⟶ X}
    (e : f ≫ g = 𝟙 X) (x : X) : g (f x) = x :=
  CategoryTheory.congr_fun e x

theorem apply_comp_zero {X Y Z : ModuleCat.{u} A} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : f ≫ g = 0) (x : X) : g (f x) = 0 :=
  CategoryTheory.congr_fun e x

theorem cycle_condition (n : ℕ) (x : D.X n) :
    x ∈ LinearMap.ker (D.sc n).g.hom ↔ D.d n (n+1) x = 0 := by
  change D.d n ((up).next n) x = 0 ↔ _
  rw [next_eq]

def cycleRep (n : ℕ) (x : D.X n) (hx : D.d n (n+1) x = 0) : D.cycles n :=
  (D.sc n).moduleCatCyclesIso.inv ⟨x, (cycle_condition D n x).mpr hx⟩

theorem iCycles_cycleRep (n : ℕ) (x : D.X n) (hx : D.d n (n+1) x = 0) :
    D.iCycles n (cycleRep D n x hx) = x := by
  exact apply_comp_eq (D.sc n).moduleCatCyclesIso_inv_iCycles ⟨x,(cycle_condition D n x).mpr hx⟩

def cycleClass (n : ℕ) (x : D.X n) (hx : D.d n (n+1) x = 0) : D.homology n :=
  D.homologyπ n (cycleRep D n x hx)

theorem cycleClass_lift (n : ℕ) (z : D.homology n) :
    ∃ (x : D.X n) (hx : D.d n (n+1) x = 0), cycleClass D n x hx = z := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ n)).mp inferInstance z
  let k := (D.sc n).moduleCatCyclesIso.hom x
  refine ⟨k.1, (cycle_condition D n k.1).mp k.2, ?_⟩
  unfold cycleClass cycleRep
  congr 1
  exact apply_comp_id (D.sc n).moduleCatCyclesIso.hom_inv_id x

theorem cycleClass_zero_iff (n : ℕ) (x : D.X n) (hx : D.d n (n+1) x = 0) :
    cycleClass D n x hx = 0 ↔ ∃ y : D.X ((up).prev n), D.d ((up).prev n) n y = x := by
  change (D.sc n).homologyπ ((D.sc n).moduleCatCyclesIso.inv ⟨x,(cycle_condition D n x).mpr hx⟩) = 0 ↔ _
  have hi := (ModuleCat.mono_iff_injective (D.sc n).moduleCatHomologyIso.hom).mp inferInstance
  rw [← hi.eq_iff, map_zero,
    apply_comp_eq_comp (D.sc n).π_moduleCatCyclesIso_hom,
    apply_comp_id (D.sc n).moduleCatCyclesIso.inv_hom_id]
  change ((D.sc n).moduleCatHomologyπ ⟨x,(cycle_condition D n x).mpr hx⟩ = 0) ↔ _
  rw [show (D.sc n).moduleCatHomologyπ ⟨x,(cycle_condition D n x).mpr hx⟩ = Submodule.Quotient.mk ⟨x,(cycle_condition D n x).mpr hx⟩ from rfl,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

theorem cycleClass_map (f : D ⟶ E) (n : ℕ) (x : D.X n) (hx : D.d n (n+1) x = 0) :
    ∃ hy : E.d n (n+1) (f.f n x) = 0,
      HomologicalComplex.homologyMap f n (cycleClass D n x hx) =
        cycleClass E n (f.f n x) hy := by
  have hy : E.d n (n+1) (f.f n x) = 0 := by
    rw [apply_comp_eq_comp (f.comm n (n+1)), hx, map_zero]
  refine ⟨hy, ?_⟩
  unfold cycleClass
  rw [apply_comp_eq_comp (HomologicalComplex.homologyπ_naturality f n)]
  congr 1
  apply (ModuleCat.mono_iff_injective (E.iCycles n)).mp inferInstance
  rw [apply_comp_eq_comp (HomologicalComplex.cyclesMap_i f n), iCycles_cycleRep,
    iCycles_cycleRep]

theorem cycleClass_add (n : ℕ) (x y : D.X n)
    (hx : D.d n (n+1) x = 0) (hy : D.d n (n+1) y = 0) :
    cycleClass D n (x+y) (by rw [map_add,hx,hy,add_zero]) =
      cycleClass D n x hx + cycleClass D n y hy := by
  let a : LinearMap.ker (D.sc n).g.hom := ⟨x, (cycle_condition D n x).mpr hx⟩
  let b : LinearMap.ker (D.sc n).g.hom := ⟨y, (cycle_condition D n y).mpr hy⟩
  change D.homologyπ n ((D.sc n).moduleCatCyclesIso.inv (a+b)) =
    D.homologyπ n ((D.sc n).moduleCatCyclesIso.inv a) +
      D.homologyπ n ((D.sc n).moduleCatCyclesIso.inv b)
  have hab : (D.sc n).moduleCatCyclesIso.inv (a+b) =
      (D.sc n).moduleCatCyclesIso.inv a + (D.sc n).moduleCatCyclesIso.inv b :=
    map_add (D.sc n).moduleCatCyclesIso.inv.hom a b
  rw [hab, map_add]

end
end GLCAmitsurAugmentation

namespace GLCAmitsurAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "T" => GLCAmitsurTotal.total A B C
local notation "U" => total A B C
local notation "F" => augmentation A B C
local notation "J" => headIn A B C
local notation "P" => headOut A B C
local notation "I" => tailIn A B C
local notation "R" => tailOut A B C
variable [Module.FaithfullyFlat A B]

theorem hasPrimitive (n : ℕ) (x : (T).X n) (hx : (T).d n (n+1) x = 0) :
    ∃ y : (T).X ((up).prev n), (T).d ((up).prev n) n y = x := by
  have h := GLCAmitsurTotal.total_acyclic A B C n
  rw [HomologicalComplex.exactAt_iff, ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h
  exact (h x).mp ((cycle_condition (T) n x).mpr hx)

theorem injectiveClass (n : ℕ) (x : C.X n) (hx : C.d n (n+1) x = 0)
    (hf : HomologicalComplex.homologyMap (F) n (cycleClass C n x hx) = 0) :
    cycleClass C n x hx = 0 := by
  obtain ⟨hy, hm⟩ := cycleClass_map C (U) (F) n x hx
  have hbound := (cycleClass_zero_iff (U) n ((F).f n x) hy).mp (hm.symm.trans hf)
  apply (cycleClass_zero_iff C n x hx).mpr
  cases n with
  | zero =>
    rw [prev_zero] at hbound ⊢
    obtain ⟨w, hw⟩ := hbound
    have hw' : (F).f 0 x = 0 := by
      change (U).d 0 0 w = _ at hw
      rw [(U).shape 0 0 (by decide)] at hw
      change 0 = _ at hw
      exact hw.symm
    have hz : (T).d 0 1 ((J) 0 x) = 0 := by
      rw [apply_comp_eq (head_d A B C 0)]
      change (I) 0 ((F).f 0 x) + (J) 1 (C.d 0 1 x) = 0
      rw [hw', hx, map_zero, map_zero, add_zero]
    have hp := hasPrimitive A B C 0 _ hz
    rw [prev_zero] at hp
    obtain ⟨z, hz'⟩ := hp
    refine ⟨(P) 0 z, ?_⟩
    change C.d 0 0 ((P) 0 z) = x
    rw [C.shape 0 0 (by decide)]
    change 0 = x
    rw [(T).shape 0 0 (by decide)] at hz'
    change 0 = _ at hz'
    have ht := congrArg ((P) 0) hz'
    rw [map_zero, apply_comp_id (head_split A B C 0)] at ht
    exact ht
  | succ n =>
    rw [prev_succ] at hbound ⊢
    obtain ⟨w, hw⟩ := hbound
    have hz : (T).d (n+1) (n+1+1) ((J) (n+1) x + (I) n w) = 0 := by
      rw [map_add, apply_comp_eq (head_d A B C (n+1)),
        apply_comp_eq (tail_d A B C n)]
      change (I) (n+1) ((F).f (n+1) x) + (J) (n+1+1) (C.d (n+1) (n+1+1) x) +
        -((I) (n+1) ((U).d n (n+1) w)) = 0
      rw [hx, map_zero, add_zero, hw, add_neg_cancel]
    have hp := hasPrimitive A B C (n+1) _ hz
    rw [prev_succ] at hp
    obtain ⟨z, hz'⟩ := hp
    refine ⟨(P) n z, ?_⟩
    change C.d n (n+1) ((P) n z) = x
    rw [← apply_comp_eq_comp (out_d A B C n), hz', map_add,
      apply_comp_id (head_split A B C (n+1)),
      apply_comp_zero (tail_head A B C n), add_zero]

theorem surjectiveClass (n : ℕ) (y : (U).homology n) :
    ∃ x : C.homology n, HomologicalComplex.homologyMap (F) n x = y := by
  obtain ⟨y, hy, rfl⟩ := cycleClass_lift (U) n y
  have hz : (T).d (n+1) (n+1+1) ((I) n y) = 0 := by
    rw [apply_comp_eq (tail_d A B C n)]
    change -((I) (n+1) ((U).d n (n+1) y)) = 0
    rw [hy, map_zero, neg_zero]
  have hp := hasPrimitive A B C (n+1) _ hz
  rw [prev_succ] at hp
  obtain ⟨z, hz'⟩ := hp
  have hx : C.d n (n+1) ((P) n z) = 0 := by
    rw [← apply_comp_eq_comp (out_d A B C n), hz',
      apply_comp_zero (tail_head A B C n)]
  refine ⟨cycleClass C n _ hx, ?_⟩
  obtain ⟨hfx, hf⟩ := cycleClass_map C (U) (F) n _ hx
  rw [hf]
  cases n with
  | zero =>
    have hs : (J) 0 ((P) 0 z) = z := apply_comp_id (split_zero A B C) z
    have hh := apply_comp_eq (head_d A B C 0) ((P) 0 z)
    change (T).d 0 1 ((J) 0 ((P) 0 z)) =
      (I) 0 ((F).f 0 ((P) 0 z)) + (J) 1 (C.d 0 1 ((P) 0 z)) at hh
    rw [hs, hx, map_zero, add_zero, hz'] at hh
    have hh' := congrArg ((R) 0) hh
    rw [apply_comp_id (tail_split A B C 0),
      apply_comp_id (tail_split A B C 0)] at hh'
    congr 1
    exact hh'.symm
  | succ n =>
    have hs : (J) (n+1) ((P) (n+1) z) + (I) n ((R) n z) = z :=
      CategoryTheory.congr_fun (split_succ A B C n) z
    rw [← hs, map_add, apply_comp_eq (head_d A B C (n+1)),
      apply_comp_eq (tail_d A B C n)] at hz'
    change (I) (n+1) ((F).f (n+1) ((P) (n+1) z)) +
      (J) (n+1+1) (C.d (n+1) (n+1+1) ((P) (n+1) z)) +
      -((I) (n+1) ((U).d n (n+1) ((R) n z))) = (I) (n+1) y at hz'
    rw [hx, map_zero, add_zero, ← map_neg, ← map_add] at hz'
    have hh := congrArg ((R) (n+1)) hz'
    rw [apply_comp_id (tail_split A B C (n+1)),
      apply_comp_id (tail_split A B C (n+1))] at hh
    have he : (F).f (n+1) ((P) (n+1) z) = y + (U).d n (n+1) ((R) n z) := by
      apply (sub_eq_iff_eq_add).mp
      simpa only [sub_eq_add_neg] using hh
    have hb : (U).d (n+1) (n+1+1) ((U).d n (n+1) ((R) n z)) = 0 :=
      CategoryTheory.congr_fun ((U).d_comp_d n (n+1) (n+1+1)) ((R) n z)
    have eq : cycleClass (U) (n+1) _ hfx =
        cycleClass (U) (n+1) (y + (U).d n (n+1) ((R) n z))
          (by rw [map_add, hy, hb, add_zero]) := by
      congr 1
    have hb' : cycleClass (U) (n+1) _ hb = 0 := by
      apply (cycleClass_zero_iff (U) _ _ hb).mpr
      rw [prev_succ]
      exact ⟨(R) n z, rfl⟩
    rw [eq, cycleClass_add (U) _ _ _ hy hb, hb', add_zero]

/-- The actual augmentation is a quasi-isomorphism for every nonnegative
cochain complex over the base of a faithfully flat commutative algebra. -/
theorem augmentation_quasiIso : QuasiIso (F) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hinj : Function.Injective (HomologicalComplex.homologyMap (F) n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x, hz, rfl⟩ := cycleClass_lift C n x
    exact injectiveClass A B C n x hz hx
  haveI := (ModuleCat.mono_iff_injective _).mpr hinj
  haveI := (ModuleCat.epi_iff_surjective _).mpr (surjectiveClass A B C n)
  exact isIso_of_mono_of_epi _
end
end GLCAmitsurAugmentation
