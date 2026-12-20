import GLCProjectiveStandard
import GLCProjectiveLineCechSections
import GLCAffineCartierEdges
import GLCAffineCartierPatchIso

/-!
## Global tensor products of the integer twists on standard Proj

First describe a family by its coordinate maps into the two chart
pushforwards. Multiply sections, test equality in the chart frames,
and prove the resulting sheaf pairing represents all bilinear maps.
Then construct those coordinates from the actual matching square and
transport them to Proj through Shift.direct. The same product computes
multiplication of the localized homogeneous fractions on chart opens.

The tensor object chosen for indices m and n is the sheaf in degree
m+n. The constraints thus come from equalities of integer indices.
Their action is checked on arbitrary products on every open before
proving the coherence equations using the induced tensor of morphisms.
-/

namespace GLC1.ProjectiveLine.ShiftProduct
open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback
open GLCAffineCartier.Regular GLCAffineCartier.Forms GLCAffineCartier.Signed
open TwoChart (Side model chartMap)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 1600
local notation "𝒪₁" A => SheafOfModules.unit (Scheme.ringCatSheaf A)
variable {Z Y : Scheme.{u}}

section
def value {M : Z.Modules} {j : Y ⟶ Z}
    (a : M ⟶ (push j).obj (𝒪₁ Y)) (U : Z.Opens) (x : Sec M U) : Γ(Y, j ⁻¹ᵁ U) :=
  a.val.app (op U) x

/-- Chart coordinates, locally free on each chart and closed under products and one. -/
structure Coordinates (M : ℤ → Z.Modules) (j : Side.{u} → (Y ⟶ Z)) where
  read : ∀ n i, M n ⟶ (push (j i)).obj (𝒪₁ Y)
  opened : ∀ i, IsOpenImmersion (j i)
  cover : ∀ z : Z, ∃ i, z ∈ Set.range (j i).base
  free : ∀ n i (U : Z.Opens), (U : Set Z) ⊆ Set.range (j i).base → Function.Bijective (value (read n i) U)
  products : ∀ m n U (x : Sec (M m) U) (y : Sec (M n) U), ∃ t : Sec (M (m+n)) U,
    ∀ i, value (read (m+n) i) U t = value (read m i) U x * value (read n i) U y
  one : ∃ t : Sec (M 0) ⊤, ∀ i, value (read 0 i) ⊤ t = 1

variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)
def patches : Patches Z where
  small U := ∃ i, (U : Set Z) ⊆ Set.range (j i).base
  down h e := by obtain ⟨i, g⟩ := e; exact ⟨i, Set.Subset.trans h g⟩
  cover z := by
    obtain ⟨i, hi⟩ := a.cover z
    letI := a.opened i
    exact ⟨(j i).opensRange, hi, i, Set.Subset.rfl⟩

theorem read_res (n : ℤ) (i : Side.{u}) {U V : Z.Opens} (f : V ⟶ U) (x : Sec (M n) U) :
    value (a.read n i) V ((M n).val.map f.op x) =
      Y.presheaf.map ((TopologicalSpace.Opens.map (j i).base).map f).op (value (a.read n i) U x) :=
  (PresheafOfModules.naturality_apply (a.read n i).val f.op x)

theorem detect (n : ℤ) (U : Z.Opens) {x y : Sec (M n) U}
    (h : ∀ i, value (a.read n i) U x = value (a.read n i) U y) : x = y := by
  apply (patches a).detect (N := M n) (U := U)
  rintro V f ⟨i, hi⟩
  apply (a.free n i V hi).1
  rw [read_res, read_res, h]

theorem read_add (n : ℤ) (i : Side.{u}) (U : Z.Opens) (x y : Sec (M n) U) :
    value (a.read n i) U (x+y) = value (a.read n i) U x + value (a.read n i) U y :=
  map_add ((a.read n i).val.app (op U)).hom x y

theorem read_smul (n : ℤ) (i : Side.{u}) (U : Z.Opens) (r : Γ(Z, U)) (x : Sec (M n) U) :
    value (a.read n i) U (r • x) = (j i).app U r * value (a.read n i) U x :=
  ((a.read n i).val.app (op U)).hom.map_smul r x

end

section
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)

def times (m n : ℤ) (U : Z.Opens) (x : Sec (M m) U) (y : Sec (M n) U) :=
  (a.products m n U x y).choose

theorem times_read (m n : ℤ) (U : Z.Opens) (x : Sec (M m) U) (y : Sec (M n) U) (i : Side.{u}) :
    value (a.read (m+n) i) U (times a m n U x y) =
      value (a.read m i) U x * value (a.read n i) U y :=
  (a.products m n U x y).choose_spec i

def pairing (m n : ℤ) : Bilinear (M m) (M n) (M (m+n)) where
  app U := LinearMap.mk₂ Γ(Z, U) (times a m n U)
    (by
      intro x y z
      apply detect a (m+n) U
      intro i
      rw [times_read, read_add, read_add, times_read, times_read, add_mul])
    (by
      intro r x y
      apply detect a (m+n) U
      intro i
      rw [times_read, read_smul, read_smul, times_read, mul_assoc])
    (by
      intro x y z
      apply detect a (m+n) U
      intro i
      rw [times_read, read_add, read_add, times_read, times_read, mul_add])
    (by
      intro r x y
      apply detect a (m+n) U
      intro i
      rw [times_read, read_smul, read_smul, times_read, mul_left_comm])
  res := by
    intro U V f x y
    change (M (m+n)).val.map f.op (times a m n U x y) = times a m n V _ _
    apply detect a (m+n) V
    intro i
    rw [read_res, times_read, times_read, read_res, read_res]
    exact map_mul (Y.presheaf.map _).hom _ _

/-- The universal property includes arbitrary target module sheaves. -/
theorem universal (m n : ℤ) : IsTensor (pairing a m n) := by
  apply tensor_of_frames (patches a)
  rintro U ⟨i, hi⟩
  obtain ⟨w, hw⟩ := (a.free m i U hi).2 1
  letI := a.opened i
  letI := (j i).isIso_app U hi
  refine ⟨w, ?_, ?_⟩
  · apply (Function.Bijective.of_comp_iff' (a.free m i U hi) _).mp
    have h : value (a.read m i) U ∘ (fun r : Γ(Z, U) => r • w) = (j i).app U := by
      funext r
      rw [Function.comp_apply, read_smul, hw, mul_one]
    rw [h]
    exact ConcreteCategory.bijective_of_isIso _
  · apply (Function.Bijective.of_comp_iff' (a.free (m+n) i U hi) _).mp
    have h : value (a.read (m+n) i) U ∘ (pairing a m n).app U w = value (a.read n i) U := by
      funext x
      change value _ U (times a m n U w x) = _
      rw [times_read, hw, one_mul]
    rw [h]
    exact a.free n i U hi

end

section
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)

def unitHom : (𝒪₁ Z) ⟶ M 0 :=
  ((M 0).unitHomEquiv.trans (sectionsTop _)).symm a.one.choose

theorem unit_read (U : Z.Opens) (r : Γ(Z, U)) (i : Side.{u}) :
    value (a.read 0 i) U ((unitHom a).val.app (op U) r) = (j i).app U r := by
  let f : U ⟶ ⊤ := homOfLE le_top
  change value _ U (r • (M 0).val.map f.op a.one.choose) = _
  rw [read_smul, read_res, a.one.choose_spec]
  rw [show Y.presheaf.map ((TopologicalSpace.Opens.map (j i).base).map f).op 1 = 1 from
    map_one (Y.presheaf.map _).hom, mul_one]

def unitIso : (𝒪₁ Z) ≅ M 0 := by
  letI : IsIso (unitHom a) := by
    apply patch_iso (patches a)
    rintro U ⟨i, hi⟩
    letI := a.opened i
    letI := (j i).isIso_app U hi
    apply (Function.Bijective.of_comp_iff' (a.free 0 i U hi) _).mp
    change Function.Bijective (fun r : Γ(Z, U) =>
      value (a.read 0 i) U ((unitHom a).val.app (op U) r))
    simp only [unit_read]
    exact ConcreteCategory.bijective_of_isIso _
  exact asIso (unitHom a)

def move {m n : ℤ} (h : m = n) : M m ≅ M n :=
  eqToIso (congrArg M h)

theorem move_read {m n : ℤ} (h : m = n) (U : Z.Opens) (x : Sec (M m) U) (i : Side.{u}) :
    value (a.read n i) U ((move (M := M) h).hom.val.app (op U) x) =
      value (a.read m i) U x := by
  subst n
  rfl

end

section
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)

theorem associate (l m n : ℤ) (U : Z.Opens)
    (x : Sec (M l) U) (y : Sec (M m) U) (z : Sec (M n) U) :
    (move (M := M) (add_assoc l m n)).hom.val.app (op U)
      (times a (l+m) n U (times a l m U x y) z) =
        times a l (m+n) U x (times a m n U y z) := by
  apply detect a _ U
  intro i
  rw [move_read, times_read, times_read, times_read, times_read, mul_assoc]

theorem exchange (m n : ℤ) (U : Z.Opens) (x : Sec (M m) U) (y : Sec (M n) U) :
    (move (M := M) (add_comm m n)).hom.val.app (op U) (times a m n U x y) =
      times a n m U y x := by
  apply detect a _ U
  intro i
  rw [move_read, times_read, times_read, mul_comm]

theorem unit_left (m : ℤ) (U : Z.Opens) (r : Γ(Z, U)) (x : Sec (M m) U) :
    (move (M := M) (zero_add m)).hom.val.app (op U)
      (times a 0 m U ((unitIso a).hom.val.app (op U) r) x) = r • x := by
  apply detect a _ U
  intro i
  rw [move_read, times_read, read_smul]
  exact congrArg (· * value (a.read m i) U x) (unit_read a U r i)

theorem unit_right (m : ℤ) (U : Z.Opens) (x : Sec (M m) U) (r : Γ(Z, U)) :
    (move (M := M) (add_zero m)).hom.val.app (op U)
      (times a m 0 U x ((unitIso a).hom.val.app (op U) r)) = r • x := by
  apply detect a _ U
  intro i
  rw [move_read, times_read, read_smul, mul_comm]
  exact congrArg (· * value (a.read m i) U x) (unit_read a U r i)

end

section
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)

variable {L B C D : Z.Modules}

def lift {b : Bilinear L B C} (h : IsTensor b) (d : Bilinear L B D) : C ⟶ D :=
  (h D d).exists.choose

theorem lift_apply {b : Bilinear L B C} (h : IsTensor b) (d : Bilinear L B D)
    (U : Z.Opens) (x : Sec L U) (y : Sec B U) :
    (lift h d).val.app (op U) (b.app U x y) = d.app U x y :=
  (h D d).exists.choose_spec U x y

theorem unique {b : Bilinear L B C} (h : IsTensor b) (u : C ⟶ C)
    (hu : ∀ U x y, u.val.app (op U) (b.app U x y) = b.app U x y) : u = 𝟙 _ :=
  (h C b).unique hu (fun _ _ _ => rfl)

/-- The canonical comparison from any other representing tensor to the twist of sum degree. -/
def compare (m n : ℤ) {T : Z.Modules} {b : Bilinear (M m) (M n) T} (h : IsTensor b) :
    T ≅ M (m+n) where
  hom := lift h (pairing a m n)
  inv := lift (universal a m n) b
  hom_inv_id := by
    apply unique h
    intro U x y
    exact (congrArg ((lift (universal a m n) b).val.app (op U))
      (lift_apply h (pairing a m n) U x y)).trans (lift_apply (universal a m n) b U x y)
  inv_hom_id := by
    apply unique (universal a m n)
    intro U x y
    exact (congrArg ((lift h (pairing a m n)).val.app (op U))
      (lift_apply (universal a m n) b U x y)).trans (lift_apply h (pairing a m n) U x y)

theorem compare_apply (m n : ℤ) {T : Z.Modules} {b : Bilinear (M m) (M n) T} (h : IsTensor b)
    (U : Z.Opens) (x : Sec (M m) U) (y : Sec (M n) U) :
    (compare a m n h).hom.val.app (op U) (b.app U x y) = times a m n U x y :=
  lift_apply h (pairing a m n) U x y

theorem move_unique {m n : ℤ} (h : m = n) (u : M m ⟶ M n)
    (hu : ∀ i U x, value (a.read n i) U (u.val.app (op U) x) = value (a.read m i) U x) :
    u = (move (M := M) h).hom := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply detect a n U
  intro i
  exact (hu i U x).trans (move_read a h U x i).symm

end

section
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)

variable {m n r s : ℤ} (f : M m ⟶ M r) (g : M n ⟶ M s)
def pre : Bilinear (M m) (M n) (M (r+s)) where
  app U := ((pairing a r s).app U).compl₁₂
    (show Sec (M m) U →ₗ[Γ(Z, U)] Sec (M r) U from (f.val.app (op U)).hom)
    (show Sec (M n) U →ₗ[Γ(Z, U)] Sec (M s) U from (g.val.app (op U)).hom)
  res := by
    intro U V i x y
    change (M (r+s)).val.map i.op ((pairing a r s).app U
      (f.val.app (op U) x) (g.val.app (op U) y)) = _
    rw [(pairing a r s).res, ← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
    rfl

/-- Tensor the actual sheaf maps using the universal property. -/
def tensorHom : M (m+n) ⟶ M (r+s) :=
  lift (universal a m n) (pre a f g)

theorem tensorHom_apply (U : Z.Opens) (x : Sec (M m) U) (y : Sec (M n) U) :
    (tensorHom a f g).val.app (op U) (times a m n U x y) =
      times a r s U (f.val.app (op U) x) (g.val.app (op U) y) :=
  lift_apply (universal a m n) (pre a f g) U x y

theorem tensormove (p : m = r) (q : n = s) :
    tensorHom a (move (M := M) p).hom (move (M := M) q).hom =
      (move (M := M) (congrArg₂ (· + ·) p q)).hom := by
  subst r s
  apply unique (universal a m n)
  intro U x y
  exact tensorHom_apply a (𝟙 _) (𝟙 _) U x y

theorem tensorLeft (p : m = r) (l : ℤ) :
    tensorHom a (𝟙 (M l)) (move (M := M) p).hom =
      (move (M := M) (congrArg (l + ·) p)).hom := tensormove a rfl p

theorem tensorRight (p : m = r) (l : ℤ) :
    tensorHom a (move (M := M) p).hom (𝟙 (M l)) =
      (move (M := M) (congrArg (· + l) p)).hom := tensormove a p rfl

theorem compose {l : ℤ} (p : m = n) (q : n = l) :
    (move (M := M) p).hom ≫ (move (M := M) q).hom = (move (M := M) (p.trans q)).hom := by
  subst n l
  exact Category.id_comp _

end

section
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)

local notation "μ" h:max => Iso.hom (move (M := M) h)

theorem pentagon (l m n r : ℤ) :
    tensorHom a (μ (add_assoc l m n)) (𝟙 (M r)) ≫
      μ (add_assoc l (m+n) r) ≫ tensorHom a (𝟙 (M l)) (μ (add_assoc m n r)) =
    μ (add_assoc (l+m) n r) ≫ μ (add_assoc l m (n+r)) := by
  rw [tensorRight, tensorLeft, compose, compose, compose]

theorem triangle (m n : ℤ) :
    μ (add_assoc m 0 n) ≫ tensorHom a (𝟙 (M m)) (μ (zero_add n)) =
    tensorHom a (μ (add_zero m)) (𝟙 (M n)) := by
  rw [tensorLeft, tensorRight, compose]

theorem hexagon (l m n : ℤ) :
    μ (add_assoc l m n) ≫ μ (add_comm l (m+n)) ≫ μ (add_assoc m n l) =
    tensorHom a (μ (add_comm l m)) (𝟙 (M n)) ≫
      μ (add_assoc m l n) ≫ tensorHom a (𝟙 (M m)) (μ (add_comm l n)) := by
  rw [tensorRight, tensorLeft, compose, compose, compose, compose]

theorem second_hexagon (l m n : ℤ) :
    μ ((add_assoc l m n).symm) ≫ μ (add_comm (l+m) n) ≫ μ ((add_assoc n l m).symm) =
    tensorHom a (𝟙 (M l)) (μ (add_comm m n)) ≫
      μ ((add_assoc l n m).symm) ≫ tensorHom a (μ (add_comm l n)) (𝟙 (M m)) := by
  rw [tensorLeft, tensorRight, compose, compose, compose, compose]

theorem symmetry (l m : ℤ) :
    μ (add_comm l m) ≫ μ (add_comm m l) = 𝟙 (M (l+m)) := by
  rw [compose]
  rfl

end

section
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)

variable {W : Scheme.{u}} (e : Z ≅ W) (N : ℤ → W.Modules)
  (t : ∀ n, (push e.hom).obj (M n) ≅ N n)
/-- Carry the coordinates across an isomorphism of schemes and isomorphisms of each twist. -/
def forward : Coordinates N (fun i => j i ≫ e.hom) where
  read n i := (t n).inv ≫ (push e.hom).map (a.read n i)
  opened i := by
    letI := a.opened i
    exact IsOpenImmersion.comp _ _
  cover z := by
    obtain ⟨i, y, hy⟩ := a.cover (e.inv.base z)
    refine ⟨i, y, ?_⟩
    change e.hom.base ((j i).base y) = _
    rw [hy]
    exact congrArg (fun f : W ⟶ W => f.base z) e.inv_hom_id
  free n i U hu := by
    have h : (↑(e.hom ⁻¹ᵁ U) : Set Z) ⊆ Set.range (j i).base := by
      intro x hx
      obtain ⟨y, hy⟩ := hu (show e.hom.base x ∈ U from hx)
      exact ⟨y, e.hom.isOpenEmbedding.injective hy⟩
    have g := ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation.{u} W.ringCatSheaf (op U)).mapIso (t n).symm).hom
    exact (a.free n i _ h).comp g
  products m n U x y := by
    obtain ⟨z, h⟩ := a.products m n (e.hom ⁻¹ᵁ U)
      ((t m).inv.val.app (op U) x) ((t n).inv.val.app (op U) y)
    refine ⟨(t (m+n)).hom.val.app (op U) z, ?_⟩
    intro i
    have eq := congrArg (fun f : (push e.hom).obj (M (m+n)) ⟶ (push e.hom).obj (M (m+n)) =>
      f.val.app (op U) z) (t (m+n)).hom_inv_id
    exact (congrArg (value (a.read (m+n) i) (e.hom ⁻¹ᵁ U)) eq).trans (h i)
  one := by
    obtain ⟨z, h⟩ := a.one
    refine ⟨(t 0).hom.val.app (op ⊤) z, ?_⟩
    intro i
    have eq := congrArg (fun f : (push e.hom).obj (M 0) ⟶ (push e.hom).obj (M 0) =>
      f.val.app (op ⊤) z) (t 0).hom_inv_id
    exact (congrArg (value (a.read 0 i) ⊤) eq).trans (h i)

end

section
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Y ⟶ Z)} (a : Coordinates M j)

variable {W : Scheme.{u}} (e : Z ≅ W) (N : ℤ → W.Modules)
  (t : ∀ n, (push e.hom).obj (M n) ≅ N n)

theorem forward_times (m n : ℤ) (U : W.Opens) (x : Sec (N m) U) (y : Sec (N n) U) :
    (t (m+n)).inv.val.app (op U) (times (forward a e N t) m n U x y) =
      times a m n (e.hom ⁻¹ᵁ U) ((t m).inv.val.app (op U) x) ((t n).inv.val.app (op U) y) := by
  apply detect a (m+n) (e.hom ⁻¹ᵁ U)
  intro i
  rw [times_read a]
  exact times_read (forward a e N t) m n U x y i

theorem forward_unit (U : W.Opens) (x : Γ(W, U)) :
    (t 0).inv.val.app (op U) ((unitIso (forward a e N t)).hom.val.app (op U) x) =
      (unitIso a).hom.val.app (op (e.hom ⁻¹ᵁ U)) (e.hom.app U x) := by
  apply detect a 0 (e.hom ⁻¹ᵁ U)
  intro i
  exact (unit_read (forward a e N t) U x i).trans (unit_read a _ (e.hom.app U x) i).symm

end

section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "A" => Spec (CommRingCat.of (Polynomial k))
variable {M : ℤ → Z.Modules} {j : Side.{u} → (Spec (CommRingCat.of (Polynomial k)) ⟶ Z)} (a : Coordinates M j)

def cut (i : Side.{u}) : Z.Opens := by
  letI := a.opened i
  exact (j i).opensRange

def parameter (i : Side.{u}) : Γ(A, j i ⁻¹ᵁ cut a i) ≃+* Polynomial k := by
  letI := a.opened i
  have h : j i ⁻¹ᵁ cut a i = ⊤ := (j i).preimage_opensRange
  exact ((A).presheaf.mapIso (eqToIso h).symm.op ≪≫
    Scheme.ΓSpecIso (.of (Polynomial k))).commRingCatIsoToRingEquiv

/-- All polynomial coefficients are realized uniquely on a full chart. -/
def polynomial (n : ℤ) (i : Side.{u}) :
    Sec (M n) (cut a i) ≃ Polynomial k :=
  (Equiv.ofBijective _ (a.free n i (cut a i) (Set.Subset.refl _))).trans (parameter a i).toEquiv

theorem polynomial_times (m n : ℤ) (i : Side.{u})
    (x : Sec (M m) (cut a i)) (y : Sec (M n) (cut a i)) :
    polynomial a (m+n) i (times a m n _ x y) = polynomial a m i x * polynomial a n i y := by
  change parameter a i (value (a.read (m+n) i) _ (times a m n _ x y)) = _
  rw [times_read, map_mul]
  rfl

def shifted (n : ℤ) (i : Side.{u}) :
    Sec (M n) (cut a i) ≃ Shift.piece (Shift.generator k (Standard.index i)) n :=
  (polynomial a n i).trans ((Standard.coordinate k (Standard.index i)).symm.toEquiv.trans
    (Shift.basis _ _).toEquiv)

open scoped TensorProduct
/-- On either chart the product is the verified tensor map of shifted localizations. -/
theorem shifted_times (m n : ℤ) (i : Side.{u})
    (x : Sec (M m) (cut a i)) (y : Sec (M n) (cut a i)) :
    shifted a (m+n) i (times a m n _ x y) =
      Shift.multiply (Shift.generator k (Standard.index i)) m n
        (shifted a m i x ⊗ₜ[Standard.Chart k (Standard.index i)] shifted a n i y) := by
  apply Subtype.ext
  rw [Shift.multiply_val]
  let e := (Standard.coordinate k (Standard.index i)).symm
  let u := Shift.generator k (Standard.index i)
  change (Shift.basis u (m+n) (e (polynomial a (m+n) i _))).val =
    (Shift.basis u m (e (polynomial a m i x))).val * (Shift.basis u n (e (polynomial a n i y))).val
  rw [polynomial_times, map_mul, Shift.basis_product]

end

section
open GLCSchemeModuleScalar GLCSchemeModuleComposition
variable {W : Scheme.{u}} (j : Y ⟶ Z) (p : W ⟶ Y) (s : W ⟶ Z) (e : p ≫ j = s)

def mapRing (U : Z.Opens) : Γ(Y, j ⁻¹ᵁ U) →+* Γ(W, s ⁻¹ᵁ U) where
  toFun := (edge j p s e).val.app (op U)
  map_zero' := map_zero ((edge j p s e).val.app (op U)).hom
  map_add' := map_add ((edge j p s e).val.app (op U)).hom
  map_one' := by
    subst s
    have b : edge j p (p ≫ j) rfl = (push j).map (toPushUnit p) :=
      congrArg (push j).map (pullUnitIso_transpose p)
    rw [b]
    exact (toPushUnit_app p _ 1).trans (map_one (p.app _).hom)
  map_mul' := by
    subst s
    have b : edge j p (p ≫ j) rfl = (push j).map (toPushUnit p) :=
      congrArg (push j).map (pullUnitIso_transpose p)
    rw [b]
    intro x y
    have f (a : Γ(Y, j ⁻¹ᵁ U)) :
        (toPushUnit p).val.app (op (j ⁻¹ᵁ U)) a = p.app (j ⁻¹ᵁ U) a := toPushUnit_app p _ _
    exact (f (x*y)).trans ((map_mul (p.app (j ⁻¹ᵁ U)).hom x y).trans
      (congrArg₂ (fun a b : Γ(W, p ⁻¹ᵁ j ⁻¹ᵁ U) => a*b) (f x).symm (f y).symm))

end

section
variable {W : Scheme.{u}} {j : Side.{u} → (Y ⟶ Z)}
  (p q : W ⟶ Y) (s : W ⟶ Z) (h : p ≫ j .zero = s) (g : q ≫ j .infinity = s)
  (b : ℤ → Γ(W, ⊤)) {M : ℤ → Z.Modules}
  (r : ∀ n i, M n ⟶ (push (j i)).obj (functions Y))
  (sq : ∀ n, IsPullback (r n .zero) (r n .infinity) (edge _ p s h)
    (edge _ q s g ≫ (push s).map (GLCSchemeModuleScalar.scalar (b n))))
  (U : Z.Opens)
def localWeight (n : ℤ) : Γ(W, s ⁻¹ᵁ U) :=
  W.presheaf.map (homOfLE (le_top : s ⁻¹ᵁ U ≤ ⊤)).op (b n)
include sq in
theorem relation (n : ℤ) (x : Sec (M n) U) :
    mapRing _ p s h U (value (r n .zero) U x) =
      mapRing _ q s g U (value (r n .infinity) U x) * localWeight s b U n :=
  congrArg (fun f : M n ⟶ (push s).obj (functions W) => f.val.app (op U) x) (sq n).w

include sq in
theorem assemble (n : ℤ) (x : ∀ i, Γ(Y, j i ⁻¹ᵁ U))
    (hx : mapRing _ p s h U (x .zero) = mapRing _ q s g U (x .infinity) * localWeight s b U n) :
    ∃ z : Sec (M n) U, ∀ i, value (r n i) U z = x i := by
  obtain ⟨z, hz, _⟩ := (Equalizer.lift_on_open _ _ (sq n) U (x .zero) (x .infinity)).mpr hx
  exact ⟨z, fun i => by cases i; exact hz.1; exact hz.2⟩

def make (squareLaw : ∀ n, IsPullback (r n .zero) (r n .infinity) (edge _ p s h)
    (edge _ q s g ≫ (push s).map (GLCSchemeModuleScalar.scalar (b n)))) (add : ∀ m n, b (m+n) = b m * b n) (one : b 0 = 1)
    (o : ∀ i, IsOpenImmersion (j i)) (c : ∀ z : Z, ∃ i, z ∈ Set.range (j i).base)
    (f : ∀ n i (U : Z.Opens), (U : Set Z) ⊆ Set.range (j i).base →
      Function.Bijective (value (r n i) U)) : Coordinates M j where
  read := r
  opened := o
  cover := c
  free := f
  products m n V x y := by
    have mul : localWeight s b V (m+n) = localWeight s b V m * localWeight s b V n := by
      unfold localWeight
      rw [add]
      exact map_mul (W.presheaf.map _).hom _ _
    refine assemble p q s h g b r squareLaw V (m+n) (fun i => value (r m i) V x * value (r n i) V y) ?_
    rw [map_mul, map_mul, relation p q s h g b r squareLaw V m x,
      relation p q s h g b r squareLaw V n y, mul, mul_mul_mul_comm]
  one := by
    refine assemble p q s h g b r squareLaw ⊤ 0 (fun _ => 1) ?_
    rw [map_one, map_one, one_mul, localWeight, one]
    exact (map_one (W.presheaf.map _).hom).symm

end

section
open GLCSchemeModuleScalar
variable (k : Type u) [Field k]
local notation "A" => Spec (CommRingCat.of (Polynomial k))
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "p₀" => Twist.projection k Side.zero
local notation "p₁" => Twist.projection k Side.infinity
local notation "w" => Equalizer.inclusion k

def chartFrame : Twist.chartLine k ≅ functions (A) :=
  GLCAffineTildeUnit.frameIso (M := ModuleCat.of (Polynomial k) (Polynomial k))
    (LinearEquiv.refl _ _)

def readings (n : ℤ) : ∀ i : Side.{u},
    Equalizer.sheaf k n ⟶ (push (chartMap k i)).obj (functions (A))
  | .zero => Equalizer.left k n ≫ (push j₀).map (chartFrame k).hom
  | .infinity => Equalizer.right k n ≫ (push j₁).map (chartFrame k).hom

def zeroLeg := edge j₀ p₀ w rfl

def infinityLeg (n : ℤ) :=
  edge j₁ p₁ w (Twist.intersection k).w.symm ≫ (push w).map (scalar (Twist.power k n))

/-- In the two regular frames the infinity boundary carries the restricted multiplier. -/
theorem square (n : ℤ) :
    IsPullback (readings k n .zero) (readings k n .infinity) (zeroLeg k) (infinityLeg k n) := by
  refine (Equalizer.square k n).of_iso (Iso.refl _) ((push j₀).mapIso (chartFrame k))
    ((push j₁).mapIso (chartFrame k)) ((push w).mapIso (Twist.trivial p₀))
    (Category.id_comp _).symm (Category.id_comp _).symm ?_ ?_
  · unfold Equalizer.fromZero
    simp only [Functor.mapIso_hom]
    rw [boundary_post, Category.id_comp]
    exact boundary_frame _ _ _ _ (chartFrame k).hom
  · unfold Equalizer.fromInfinity infinityLeg
    simp only [Functor.mapIso_hom]
    rw [boundary_post, Twist.change_frame, ← boundary_post, ← Category.assoc]
    exact congrArg (· ≫ (push w).map (scalar (Twist.power k n)))
      (boundary_frame j₁ p₁ w (Twist.intersection k).w.symm (chartFrame k).hom)

theorem iso_bijective {L N : Z.Modules} (e : L ≅ N) (U : Z.Opens) :
    Function.Bijective (e.hom.val.app (op U)) :=
  ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} Z.ringCatSheaf (op U)).mapIso e).hom

theorem free (n : ℤ) (i : Side.{u}) (U : (model k).Opens)
    (h : U ≤ (chartMap k i).opensRange) : Function.Bijective (value (readings k n i) U) := by
  cases i
  · exact (iso_bijective ((push j₀).mapIso (chartFrame k)) U).comp (Charts.left_bijective k n U h)
  · exact (iso_bijective ((push j₁).mapIso (chartFrame k)) U).comp (Charts.right_bijective k n U h)

end

section
variable (k : Type u) [Field k]

theorem power_add (m n : ℤ) :
    Twist.power k (m+n) = Twist.power k m * Twist.power k n := by
  simp only [← Shift.shiftSection_eq, Shift.shiftSection_mul]

theorem power_zero : Twist.power k 0 = 1 := by
  rw [Twist.power, LaurentPolynomial.T_zero, map_one]

def coords : Coordinates (Equalizer.sheaf k) (chartMap k) :=
  make (Twist.projection k .zero) (Twist.projection k .infinity)
    (Equalizer.inclusion k) rfl (Twist.intersection k).w.symm (Twist.power k)
    (readings k) (square k) (power_add k) (power_zero k)
    (TwoChart.chartMap_open k) (TwoChart.chartMap_cover k) (free k)

end

section
variable (k : Type u) [Field k]

def chart (i : Side.{u}) := chartMap k i ≫ (Standard.comparison k).hom

theorem chart_eq (i : Side.{u}) : chart k i = Standard.inclusion k (Standard.index i) :=
  Standard.comparison_chart k i

/-- Coordinates on standard Proj, via the sheaf isomorphisms of the previous comparison. -/
def standard : Coordinates (Shift.sheaf k) (chart k) :=
  forward (coords k) (Standard.comparison k) (Shift.sheaf k) (Shift.direct k)

/-- The tensor product on Proj represents bilinear maps to every module sheaf. -/
theorem isTensor (m n : ℤ) : IsTensor (pairing (standard k) m n) :=
  universal (standard k) m n

def tensorIso (m n : ℤ) {T : (Standard.ProjLine k).Modules}
    {b : Bilinear (Shift.sheaf k m) (Shift.sheaf k n) T} (h : IsTensor b) :
    T ≅ Shift.sheaf k (m+n) :=
  compare (standard k) m n h

def unit : functions (Standard.ProjLine k) ≅ Shift.sheaf k 0 :=
  unitIso (standard k)

theorem gluing (m n : ℤ) (U : (Standard.ProjLine k).Opens)
    (x : Sec (Shift.sheaf k m) U) (y : Sec (Shift.sheaf k n) U) :
    (Shift.direct k (m+n)).inv.val.app (op U) (times (standard k) m n U x y) =
      times (coords k) m n ((Standard.comparison k).hom ⁻¹ᵁ U)
        ((Shift.direct k m).inv.val.app (op U) x) ((Shift.direct k n).inv.val.app (op U) y) :=
  forward_times (coords k) (Standard.comparison k) (Shift.sheaf k) (Shift.direct k) m n U x y

theorem gluing_unit (U : (Standard.ProjLine k).Opens) (x : Γ(Standard.ProjLine k, U)) :
    (Shift.direct k 0).inv.val.app (op U) ((unit k).hom.val.app (op U) x) =
      (unitIso (coords k)).hom.val.app (op ((Standard.comparison k).hom ⁻¹ᵁ U))
        ((Standard.comparison k).hom.app U x) :=
  forward_unit (coords k) (Standard.comparison k) (Shift.sheaf k) (Shift.direct k) U x

end

end
end GLC1.ProjectiveLine.ShiftProduct
