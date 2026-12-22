import GLCNonnegativeMappingCone

open CategoryTheory
open GLCNonnegativeMappingCone GLCFirstQuadrantCoordinates GLCFirstQuadrantElimination
noncomputable section
universe u
namespace GLCFirstQuadrantMappingCone
variable {R : Type u} [CommRing R]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {K L : HomologicalComplex₂ (ModuleCat.{u} R) up up}

/-- The horizontal differential is the cone map of the actual
commuting square between vertical maps. -/
def outerD (f : K ⟶ L) (p : ℕ) :
    cone (f.f p) ⟶ cone (f.f (p+1)) :=
  coneMap (K.d p (p+1)) (L.d p (p+1)) (f.comm p (p+1))

theorem outerD_square (f : K ⟶ L) (p : ℕ) :
    outerD f p ≫ outerD f (p+1) = 0 := by
  unfold outerD
  rw [coneMap_comp]
  have zero_of {a : K.X p ⟶ K.X (p+2)} {b : L.X p ⟶ L.X (p+2)}
      {h : f.f p ≫ b = a ≫ f.f (p+2)} (ha : a=0) (hb : b=0) :
      coneMap a b h = 0 := by
    subst a
    subst b
    exact coneMap_zero
  exact zero_of (K.d_comp_d _ _ _) (L.d_comp_d _ _ _)

/-- First-quadrant bicomplex obtained by taking shifted cones in every
fixed column. No negative cochain degrees are introduced. -/
def bicone (f : K ⟶ L) : HomologicalComplex₂ (ModuleCat.{u} R) up up :=
  CochainComplex.of (fun p => cone (f.f p)) (outerD f) (outerD_square f)

theorem bicone_outer (f : K ⟶ L) (p : ℕ) :
    (bicone f).d p (p+1) = outerD f p :=
  CochainComplex.of_d _ _ _ p

theorem bicone_columns_exact (f : K ⟶ L) (h : ∀ p, QuasiIso (f.f p)) (p q : ℕ) :
    ((bicone f).X p).ExactAt q := by
  letI := h p
  exact cone_exact_of_quasiIso (f.f p) q

abbrev read (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) :=
  project (bicone f) p q n e

/-- The source component of the map out of each total summand. -/
def sourceComponent (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) :
    ((bicone f).X p).X q ⟶ (K.total up).X n :=
  ModuleCat.ofHom (LinearMap.fst _ _ _) ≫ K.ιTotal up p q n e

/-- The target component of the map out of each total summand includes
the interchange sign (-1)^p. It vanishes in vertical degree zero. -/
def targetComponent (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) :
    ((bicone f).X p).X q ⟶ tailObj (L.total up) n := by
  cases q with
  | zero => exact 0
  | succ q =>
    have hn : n=(p+q)+1 := by omega
    subst n
    exact ((-1 : ℤˣ)^p) • (ModuleCat.ofHom (LinearMap.snd _ _ _) ≫ L.ιTotal up p q (p+q) rfl)

/-- The signed summand map assembling the total-level cone comparison. -/
def comparisonComponent (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) :
    ((bicone f).X p).X q ⟶ object (K.total up) (L.total up) n :=
  ModuleCat.ofHom ((sourceComponent f p q n e).hom.prod (targetComponent f p q n e).hom)


abbrev CT (f : K ⟶ L) := (bicone f).total up
abbrev TC (f : K ⟶ L) := cone (HomologicalComplex₂.total.map f up)

def comparisonF (f : K ⟶ L) (n : ℕ) : (CT f).X n ⟶ (TC f).X n :=
  (bicone f).totalDesc (fun p q e => comparisonComponent f p q n e)

theorem comparison_read (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) :
    (bicone f).ιTotal up p q n e ≫ comparisonF f n = comparisonComponent f p q n e :=
  HomologicalComplex₂.ι_totalDesc _ _ _ _ _

theorem sourceComponent_apply (f : K ⟶ L) (p q n : ℕ) (e : p+q=n)
    (z : ((bicone f).X p).X q) :
    sourceComponent f p q n e z = K.ιTotal up p q n e z.1 := rfl

theorem targetComponent_zero (f : K ⟶ L) (p n : ℕ) (e : p+0=n)
    (z : ((bicone f).X p).X 0) :
    targetComponent f p 0 n e z = 0 := rfl

theorem targetComponent_succ (f : K ⟶ L) (p q : ℕ) (e : p+(q+1)=p+q+1)
    (z : ((bicone f).X p).X (q+1)) :
    targetComponent f p (q+1) (p+q+1) e z =
      ((-1 : ℤˣ)^p) • L.ιTotal up p q (p+q) rfl z.2 := by
  change (targetComponent f p (q+1) (p+q+1) e).hom z = _
  unfold targetComponent
  rfl


theorem targetComponent_succ_at (f : K ⟶ L) (p q n : ℕ) (e : p+(q+1)=n+1)
    (z : ((bicone f).X p).X (q+1)) :
    targetComponent f p (q+1) (n+1) e z =
      ((-1 : ℤˣ)^p) • L.ιTotal up p q n (by change p+q=n; omega) z.2 := by
  have en : n=p+q := by omega
  subst n
  exact targetComponent_succ f p q e z

theorem comparison_apply (f : K ⟶ L) (p q n : ℕ) (e : p+q=n)
    (z : ((bicone f).X p).X q) :
    comparisonF f n ((bicone f).ιTotal up p q n e z) =
      (K.ιTotal up p q n e z.1, targetComponent f p q n e z) :=
  GLCAmitsurAugmentation.apply_comp_eq (comparison_read f p q n e) z

theorem outer_apply (f : K ⟶ L) (p q : ℕ) (z : ((bicone f).X p).X q) :
    ((bicone f).d p (p+1)).f q z =
      ((K.d p (p+1)).f q z.1, tailMap (L.d p (p+1)) q z.2) := by
  rw [bicone_outer]
  exact coneMapF_apply _ _ _ z

theorem inner_apply (f : K ⟶ L) (p q : ℕ) (z : ((bicone f).X p).X q) :
    ((bicone f).X p).d q (q+1) z =
      ((K.X p).d q (q+1) z.1, (f.f p).f q z.1 - tailD (L.X p) q z.2) := by
  change (cone (f.f p)).d q (q+1) z = _
  rw [cone_read]
  exact differential_apply _ _ z

theorem comparison_comm (f : K ⟶ L) (n : ℕ) :
    comparisonF f n ≫ (TC f).d n (n+1) = (CT f).d n (n+1) ≫ comparisonF f (n+1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n at e
  subst n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (TC f).d (p+q) ((p+q)+1) (comparisonF f (p+q) ((bicone f).ιTotal up p q (p+q) rfl z)) =
    comparisonF f ((p+q)+1) ((CT f).d (p+q) ((p+q)+1) ((bicone f).ιTotal up p q (p+q) rfl z))
  rw [comparison_apply, d_insertion, map_add, map_units_smul, comparison_apply, comparison_apply]
  rw [outer_apply, inner_apply]
  calc
    _ = ((K.total up).d (p+q) ((p+q)+1) (K.ιTotal up p q (p+q) rfl z.1),
      (HomologicalComplex₂.total.map f up).f (p+q) (K.ιTotal up p q (p+q) rfl z.1) -
        tailD (L.total up) (p+q) (targetComponent f p q (p+q) rfl z)) :=
      (CategoryTheory.congr_fun (cone_read (HomologicalComplex₂.total.map f up) (p+q)) _).trans
        (differential_apply _ _ _)
    _ = _ := by
      apply Prod.ext
      · exact d_insertion K p q (p+q) rfl z.1
      · change (HomologicalComplex₂.total.map f up).f (p+q) (K.ιTotal up p q (p+q) rfl z.1) -
          tailD (L.total up) (p+q) (targetComponent f p q (p+q) rfl z) =
          targetComponent f (p+1) q ((p+q)+1) _ ((K.d p (p+1)).f q z.1, tailMap (L.d p (p+1)) q z.2) +
            ((-1 : ℤˣ)^p) • targetComponent f p (q+1) ((p+q)+1) _
              ((K.X p).d q (q+1) z.1, (f.f p).f q z.1 - tailD (L.X p) q z.2)
        rw [← ModuleCat.comp_apply, HomologicalComplex₂.ιTotal_map, ModuleCat.comp_apply]
        cases q with
        | zero =>
          have ht : tailD (L.total up) p (targetComponent f p 0 p rfl z) = 0 := by
            rw [targetComponent_zero,map_zero]
          simp only [Nat.add_zero,Nat.zero_add,targetComponent_zero,map_zero,sub_zero,zero_add,targetComponent_succ]
          change _ = ((-1 : ℤˣ)^p) • (((-1 : ℤˣ)^p) •
            L.ιTotal up p 0 p rfl ((f.f p).f 0 z.1 - (0 : tailObj (L.X p) 0 ⟶ (L.X p).X 0) z.2))
          rw [smul_smul,unit_powers_square,one_smul]
          simp
        | succ q =>
          change L.ιTotal up p (q+1) (p+q+1) _ ((f.f p).f (q+1) z.1) -
            tailD (L.total up) (p+q+1) (targetComponent f p (q+1) (p+q+1) _ z) =
            targetComponent f (p+1) (q+1) (p+q+1+1) _
              ((K.d p (p+1)).f (q+1) z.1, tailMap (L.d p (p+1)) (q+1) z.2) +
            ((-1 : ℤˣ)^p) • targetComponent f p (q+1+1) (p+q+1+1) _
              ((K.X p).d (q+1) (q+1+1) z.1, (f.f p).f (q+1) z.1 - tailD (L.X p) (q+1) z.2)
          rw [targetComponent_succ_at f p q (p+q),
            targetComponent_succ_at f (p+1) q (p+q+1),
            targetComponent_succ_at f p (q+1) (p+q+1)]
          change L.ιTotal up p (q+1) (p+q+1) _ ((f.f p).f (q+1) z.1) -
            (L.total up).d (p+q) (p+q+1) (((-1 : ℤˣ)^p) • L.ιTotal up p q (p+q) rfl z.2) =
              ((-1 : ℤˣ)^(p+1)) • L.ιTotal up (p+1) q (p+q+1) _ ((L.d p (p+1)).f q z.2) +
                ((-1 : ℤˣ)^p) • (((-1 : ℤˣ)^p) • L.ιTotal up p (q+1) (p+q+1) _
                  ((f.f p).f (q+1) z.1 - (L.X p).d q (q+1) z.2))
          rw [map_units_smul,d_insertion,smul_add,smul_smul,unit_powers_square,one_smul,
            smul_smul,unit_powers_square,one_smul,map_sub,pow_succ,mul_smul,Units.neg_smul,
            one_smul,smul_neg]
          abel

/-- The actual signed total comparison map for shifted column cones. -/
def comparison (f : K ⟶ L) : CT f ⟶ TC f where
  f := comparisonF f
  comm' n m h := by
    change n+1=m at h
    subst m
    exact comparison_comm f n


def sourceIntoComponent (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) :
    (K.X p).X q ⟶ (CT f).X n :=
  ModuleCat.ofHom (LinearMap.inl _ _ _) ≫ (bicone f).ιTotal up p q n e

def targetIntoComponent (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) :
    (L.X p).X q ⟶ (CT f).X (n+1) :=
  ((-1 : ℤˣ)^p) • (ModuleCat.ofHom (LinearMap.inr _ _ _) ≫
    (bicone f).ιTotal up p (q+1) (n+1) (by change p+(q+1)=n+1; omega))

def sourceInto (f : K ⟶ L) (n : ℕ) : (K.total up).X n ⟶ (CT f).X n :=
  K.totalDesc (fun p q e => sourceIntoComponent f p q n e)

def targetInto (f : K ⟶ L) (n : ℕ) : (L.total up).X n ⟶ (CT f).X (n+1) :=
  L.totalDesc (fun p q e => targetIntoComponent f p q n e)

theorem sourceInto_read (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) (x : (K.X p).X q) :
    sourceInto f n (K.ιTotal up p q n e x) =
      (bicone f).ιTotal up p q n e (x,0) :=
  GLCAmitsurAugmentation.apply_comp_eq (HomologicalComplex₂.ι_totalDesc K _ _ _ e) x

theorem targetInto_read (f : K ⟶ L) (p q n : ℕ) (e : p+q=n) (x : (L.X p).X q) :
    targetInto f n (L.ιTotal up p q n e x) =
      ((-1 : ℤˣ)^p) • (bicone f).ιTotal up p (q+1) (n+1)
        (by change p+(q+1)=n+1; omega) (0,x) :=
  GLCAmitsurAugmentation.apply_comp_eq (HomologicalComplex₂.ι_totalDesc L _ _ _ e) x

def targetIntoTail (f : K ⟶ L) : (n : ℕ) → tailObj (L.total up) n ⟶ (CT f).X n
  | 0 => 0
  | n+1 => targetInto f n

def inverseF (f : K ⟶ L) (n : ℕ) : (TC f).X n ⟶ (CT f).X n :=
  (ModuleCat.ofHom (LinearMap.fst _ _ _)) ≫ sourceInto f n +
    (ModuleCat.ofHom (LinearMap.snd _ _ _)) ≫ targetIntoTail f n

theorem inverse_apply (f : K ⟶ L) (n : ℕ) (z : (TC f).X n) :
    inverseF f n z = sourceInto f n z.1 + targetIntoTail f n z.2 := rfl


theorem comparison_inverse (f : K ⟶ L) (n : ℕ) :
    comparisonF f n ≫ inverseF f n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n at e
  subst n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change inverseF f (p+q) (comparisonF f (p+q) ((bicone f).ιTotal up p q (p+q) rfl z)) =
    (bicone f).ιTotal up p q (p+q) rfl z
  rw [comparison_apply, inverse_apply]
  change sourceInto f (p+q) (K.ιTotal up p q (p+q) rfl z.1) + _ = _
  rw [sourceInto_read]
  cases q with
  | zero =>
    change (bicone f).ιTotal up p 0 p rfl (z.1,0) +
      targetIntoTail f p (targetComponent f p 0 p rfl z) = (bicone f).ιTotal up p 0 p rfl z
    rw [targetComponent_zero,map_zero,add_zero]
    congr 1
  | succ q =>
    change (bicone f).ιTotal up p (q+1) (p+q+1) _ (z.1,0) +
      targetInto f (p+q) (targetComponent f p (q+1) (p+q+1) _ z) =
      (bicone f).ιTotal up p (q+1) (p+q+1) _ z
    rw [targetComponent_succ, map_units_smul, targetInto_read, smul_smul,
      unit_powers_square,one_smul,← map_add]
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)

theorem sourceInto_comp (f : K ⟶ L) (n : ℕ) :
    sourceInto f n ≫ comparisonF f n =
      ModuleCat.ofHom (LinearMap.inl _ _ _) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n at e
  subst n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change comparisonF f (p+q) (sourceInto f (p+q) (K.ιTotal up p q (p+q) rfl x)) =
    (K.ιTotal up p q (p+q) rfl x,0)
  rw [sourceInto_read,comparison_apply]
  apply Prod.ext
  · rfl
  · cases q with
    | zero => exact targetComponent_zero f p p rfl _
    | succ q =>
      change targetComponent f p (q+1) (p+q+1) _ (x,0) = 0
      rw [targetComponent_succ]
      simp

theorem targetInto_comp (f : K ⟶ L) (n : ℕ) :
    targetInto f n ≫ comparisonF f (n+1) =
      ModuleCat.ofHom (LinearMap.inr _ _ _) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n at e
  subst n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change comparisonF f (p+q+1) (targetInto f (p+q) (L.ιTotal up p q (p+q) rfl x)) =
    (0,L.ιTotal up p q (p+q) rfl x)
  rw [targetInto_read,map_units_smul,comparison_apply]
  apply Prod.ext
  · change ((-1 : ℤˣ)^p) • (K.ιTotal up p (q+1) (p+q+1) _ (0 : (K.X p).X (q+1))) = 0
    rw [map_zero,smul_zero]
  · change ((-1 : ℤˣ)^p) • targetComponent f p (q+1) (p+q+1) _ (0,x) = _
    rw [targetComponent_succ,smul_smul,unit_powers_square,one_smul]

theorem inverse_comparison (f : K ⟶ L) (n : ℕ) :
    inverseF f n ≫ comparisonF f n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change comparisonF f n (inverseF f n z) = z
  rw [inverse_apply,map_add]
  have h₁ : comparisonF f n (sourceInto f n z.1) = (z.1,0) :=
    CategoryTheory.congr_fun (sourceInto_comp f n) z.1
  rw [h₁]
  cases n with
  | zero =>
    have h₂ : comparisonF f 0 (targetIntoTail f 0 z.2) = 0 := by
      have ht : targetIntoTail f 0 z.2 = 0 := rfl
      rw [ht,map_zero]
    rw [h₂,add_zero]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  | succ n =>
    have h₂ : comparisonF f (n+1) (targetIntoTail f (n+1) z.2) = (0,z.2) :=
      CategoryTheory.congr_fun (targetInto_comp f n) z.2
    rw [h₂]
    exact Prod.ext (add_zero _) (zero_add _)

/-- The signed total of the nonnegative column cones is isomorphic to
the nonnegative cone of the actual signed total map. -/
def comparisonIso (f : K ⟶ L) : CT f ≅ TC f :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => ⟨comparisonF f n,inverseF f n,comparison_inverse f n,inverse_comparison f n⟩)
    (fun i j h => by change i+1=j at h; subst j; exact comparison_comm f i)

end GLCFirstQuadrantMappingCone
