import GLCAmitsurAugmentation

/-! Finite-diagonal coordinates for the actual first-quadrant total.
This isolates the linear algebra needed for a column-zero edge lemma. -/
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators
namespace GLCFirstQuadrantCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

/-- The coordinate projection to a specified diagonal summand. -/
def project (p q n : ℕ) (_e : p+q=n) : (T).X n ⟶ (K.X p).X q :=
  K.totalDesc (fun i j (_ : i+j=n) =>
    if hp : i=p then
      if hq : j=q then eqToHom (by subst i; subst j; rfl) else 0
    else 0)

@[reassoc (attr := simp)]
theorem ι_project (p q n : ℕ) (e : p+q=n) :
    K.ιTotal up p q n e ≫ project K p q n e = 𝟙 _ := by
  simp [project]

@[reassoc]
theorem ι_project_other (i j p q n : ℕ) (e : i+j=n) (e' : p+q=n) (h : i≠p) :
    K.ιTotal up i j n e ≫ project K p q n e' = 0 := by
  simp [project, h]

theorem coord_degree (n : ℕ) (i : Fin (n+1)) : i.val+(n-i.val)=n := by
  have := i.isLt
  omega

def coordinate (n : ℕ) (i : Fin (n+1)) :=
  project K i.val (n-i.val) n (coord_degree n i)

def summandIn (n : ℕ) (i : Fin (n+1)) :=
  K.ιTotal up i.val (n-i.val) n (coord_degree n i)

theorem sum_coordinates (n : ℕ) :
    (∑ i : Fin (n+1), coordinate K n i ≫ summandIn K n i) = 𝟙 ((T).X n) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n at e
  let i : Fin (n+1) := ⟨p, by omega⟩
  rw [Preadditive.comp_sum]
  rw [Finset.sum_eq_single i]
  · have eq : q=n-p := by omega
    subst q
    dsimp only [coordinate, summandIn, i]
    simp only [Category.assoc, ι_project_assoc, Category.comp_id]
  · intro j _h hji
    have h : p≠j.val := by
      intro h
      apply hji
      exact Fin.ext h.symm
    simp only [coordinate, ← Category.assoc, ι_project_other K _ _ _ _ _ _ _ h,
      Limits.zero_comp]
  · simp

/-- Uniform signed differential on an input summand, before taking a projection. -/
theorem differential_from (p q n : ℕ) (e : p+q=n) :
    K.ιTotal up p q n e ≫ (T).d n (n+1) =
      (K.d p (p+1)).f q ≫ K.ιTotal up (p+1) q (n+1)
        (by change p+1+q=n+1; omega) +
      ((-1 : ℤˣ)^p) • ((K.X p).d q (q+1) ≫ K.ιTotal up p (q+1) (n+1)
        (by change p+(q+1)=n+1; omega)) := by
  subst n
  change _ ≫ (K.D₁ up (p+q) (p+q+1) + K.D₂ up (p+q) (p+q+1)) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show (up).Rel p (p+1) from rfl) q _
      (by change p+1+q=p+q+1; omega),
    HomologicalComplex₂.d₂_eq K up p (show (up).Rel q (q+1) from rfl) (p+q+1)
      (by change p+(q+1)=p+q+1; omega)]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ)^p) • _ = _
  rw [one_smul]

/-- The left edge is a chain map: no horizontal differential enters it. -/
def edge : (T) ⟶ K.X 0 where
  f n := project K 0 n n (Nat.zero_add n)
  comm' n m h := by
    change n+1=m at h
    subst m
    apply HomologicalComplex₂.total.hom_ext
    intro p q e
    change p+q=n at e
    rw [← Category.assoc (K.ιTotal up p q n e) ((T).d n (n+1)),
      differential_from, Preadditive.add_comp, Linear.units_smul_comp]
    cases p with
    | zero =>
      have eq : q=n := by omega
      subst q
      simp only [pow_zero, one_smul, Category.assoc, ι_project, ι_project_assoc,
        Category.id_comp, Category.comp_id]
      rw [ι_project_other K 1 n 0 (n+1) (n+1) _ _ (by decide), Limits.comp_zero, zero_add]
    | succ p =>
      have hn : p+1≠0 := Nat.succ_ne_zero _
      have hn' : p+1+1≠0 := Nat.succ_ne_zero _
      simp [Category.assoc, ι_project_other, ι_project_other_assoc, hn, hn']

end
end GLCFirstQuadrantCoordinates

namespace GLCFirstQuadrantCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

theorem differential_to_interior (p q n : ℕ) (en : p+q+1=n) :
    (T).d n (n+1) ≫ project K (p+1) (q+1) (n+1) (by omega) =
      project K p (q+1) n (by omega) ≫ (K.d p (p+1)).f (q+1) +
      ((-1 : ℤˣ)^(p+1)) •
        (project K (p+1) q n (by omega) ≫ (K.X (p+1)).d q (q+1)) := by
  subst n
  apply HomologicalComplex₂.total.hom_ext
  intro i j e
  change i+j=p+q+1 at e
  rw [← Category.assoc, differential_from, Preadditive.add_comp, Linear.units_smul_comp,
    Preadditive.comp_add, Linear.comp_units_smul]
  by_cases hi : i=p
  · subst i
    have hj : j=q+1 := by omega
    subst j
    have hn : p≠p+1 := by omega
    simp [Category.assoc, ι_project_other, ι_project_other_assoc, hn]
  · by_cases hi' : i=p+1
    · subst i
      have hj : j=q := by omega
      subst j
      have hn : p+1+1≠p+1 := by omega
      simp [Category.assoc, ι_project_other, ι_project_other_assoc, hi, hn]
    · have hn : i+1≠p+1 := by omega
      simp [Category.assoc, ι_project_other, ι_project_other_assoc, hi, hi', hn]

theorem differential_to_bottom (n : ℕ) :
    (T).d n (n+1) ≫ project K (n+1) 0 (n+1) (by omega) =
      project K n 0 n (by omega) ≫ (K.d n (n+1)).f 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j e
  change i+j=n at e
  rw [← Category.assoc, differential_from, Preadditive.add_comp, Linear.units_smul_comp]
  by_cases hi : i=n
  · subst i
    obtain rfl : j=0 := by omega
    have hn : n≠n+1 := by omega
    simp [Category.assoc, ι_project_other, ι_project_other_assoc, hn]
  · have hi₁ : i+1≠n+1 := by omega
    have hi₂ : i≠n+1 := by omega
    simp [Category.assoc, ι_project_other, ι_project_other_assoc, hi, hi₁, hi₂]

end
end GLCFirstQuadrantCoordinates

namespace GLCFirstQuadrantCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open GLCAmitsurAugmentation
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

/-- The first two coordinates of a total cocycle force its edge class to
be a horizontal cycle in vertical cohomology. -/
theorem edge_class_closed (n : ℕ) (z : (T).homology n) :
    HomologicalComplex.homologyMap (K.d 0 1) n
      (HomologicalComplex.homologyMap (edge K) n z) = 0 := by
  obtain ⟨x,hx,rfl⟩ := cycleClass_lift (T) n z
  obtain ⟨hy, he⟩ := cycleClass_map (T) (K.X 0) (edge K) n x hx
  obtain ⟨hz, hh⟩ := cycleClass_map (K.X 0) (K.X 1) (K.d 0 1) n _ hy
  rw [he, hh]
  apply (cycleClass_zero_iff (K.X 1) n _ hz).mpr
  cases n with
  | zero =>
    rw [prev_zero]
    refine ⟨0, ?_⟩
    have h := apply_comp_eq (differential_to_bottom K 0) x
    rw [hx, map_zero, ModuleCat.comp_apply] at h
    change (K.X 1).d 0 0 0 = _
    rw [map_zero]
    exact h
  | succ q =>
    rw [prev_succ]
    refine ⟨project K 1 q (q+1) (by omega) x, ?_⟩
    have h₀ := differential_to_interior K 0 q (q+1) (by omega)
    simp only [Nat.zero_add, pow_one, Units.neg_smul, one_smul] at h₀
    have h := apply_comp_eq h₀ x
    rw [hx, map_zero] at h
    change 0 = (K.d 0 1).f (q+1) (project K 0 (q+1) (q+1) (by omega) x) +
      -((K.X 1).d q (q+1) (project K 1 q (q+1) (by omega) x)) at h
    symm
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg] using h.symm

/-- The composite of the induced edge map and the first horizontal
cohomology map is zero as a morphism, not just on chosen representatives. -/
theorem homology_edge_comp (n : ℕ) :
    HomologicalComplex.homologyMap (edge K) n ≫ HomologicalComplex.homologyMap (K.d 0 1) n =
      0 := by
  apply ModuleCat.hom_ext
  ext z
  exact edge_class_closed K n z

/-- Factor the edge map through the actual kernel of the first horizontal
map on vertical cohomology. Bijectivity needs positive-column exactness. -/
def edgeToKernel (n : ℕ) :
    (T).homology n ⟶ kernel (HomologicalComplex.homologyMap (K.d 0 1) n) :=
  kernel.lift _ (HomologicalComplex.homologyMap (edge K) n) (homology_edge_comp K n)

@[reassoc (attr := simp)]
theorem edgeToKernel_read (n : ℕ) :
    edgeToKernel K n ≫ kernel.ι (HomologicalComplex.homologyMap (K.d 0 1) n) =
      HomologicalComplex.homologyMap (edge K) n :=
  kernel.lift_ι _ _ _

/-- The first page row obtained by taking actual vertical cohomology. -/
def verticalHomologyRow (q : ℕ) : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun p => (K.X p).homology q)
    (fun p => HomologicalComplex.homologyMap (K.d p (p+1)) q)
    (fun p => by
      rw [← HomologicalComplex.homologyMap_comp, K.d_comp_d,
        HomologicalComplex.homologyMap_zero])

theorem verticalHomologyRow_d (p q : ℕ) :
    (verticalHomologyRow K q).d p (p+1) =
      HomologicalComplex.homologyMap (K.d p (p+1)) q :=
  CochainComplex.of_d _ _ _ _

end
end GLCFirstQuadrantCoordinates
