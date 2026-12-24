import GLCAmitsurBarScalarClass

/-! A chosen algebra section evaluates every semilinear class at the vertex. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarRetract
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurCanonicalTracks GLCAmitsurBarScalar GLCAmitsurCanonicalFunctor
  GLCAmitsurCanonicalCosimplicial GLCAmitsurNaturalityCell GLCAmitsurCanonicalDiagram
  GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Complex A}

variable (B) (X Y)

def enter : X ⟶ ((cosimplicialFunctor (B := B)).obj X).obj ⦋0⦌ where
  f i := ModuleCat.ofHom (TensorProduct.mk A _ _ 1)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

variable {B} (e : B →ₐ[A] A)

def ev : power A B 1 →ₐ[A] A :=
  Algebra.TensorProduct.lift e (AlgHom.id A A) (fun _ _ => Commute.all _ _)

def leave (e : B →ₐ[A] A) : ((cosimplicialFunctor (B := B)).obj Y).obj ⦋0⦌ ⟶ Y where
  f i := ModuleCat.ofHom ((TensorProduct.lid A (Y.X i)).toLinearMap.comp
    ((ev e).toLinearMap.rTensor (Y.X i)))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b y
    change Y.d i j (ev e b • y) = ev e b • (Y.d i j y)
    rw [map_smul]

variable {X Y}

theorem read_map (f : X ⟶ Y) :
    enter B X ≫ (cosimplicialMap (B := B) f).app ⦋0⦌ ≫ leave Y e = f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ev e 1 • f.f i x = f.f i x
  rw [map_one, one_smul]

variable {D E : SimplexCategory ⥤ Complex A} (R : Actions B D) (S : Actions B E)

abbrev Z := LinearMap.ker (segment (scalarBar R S)).g.hom

def vertex (i : SimplexCategory) : Z R S →ₗ[A] (D.obj i ⟶ E.obj i) where
  toFun z := apps (forgetCycle R S z) i
  map_add' z w := by apply HomologicalComplex.hom_ext; intro q; rfl
  map_smul' a z := by apply HomologicalComplex.hom_ext; intro q; rfl

def atBoundary (i : SimplexCategory) (u : layer R S (-1)) :
    Homotopy (vertex R S i ((segment (scalarBar R S)).moduleCatToCycles u)) 0 where
  hom := u.val.val.1 i
  zero m n h := u.val.property.1 i m n (by change n+1 ≠ m at h; omega)
  comm q := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel q (q+1) from rfl), prevD_nat,
      HomologicalComplex.zero_f_apply, add_zero, add_comm]
    rfl

def nulls (X Y : Complex A) : Submodule A (X ⟶ Y) where
  carrier := {f | Nonempty (Homotopy f 0)}
  zero_mem' := ⟨Homotopy.refl _⟩
  add_mem' := by
    rintro a b ⟨h⟩ ⟨k⟩
    exact ⟨by simpa only [add_zero] using h.add k⟩
  smul_mem' := by
    rintro r a ⟨h⟩
    exact ⟨by simpa only [smul_zero] using h.smul r⟩

abbrev Base (X Y : Complex A) := (X ⟶ Y) ⧸ nulls X Y

theorem base_eq (f g : X ⟶ Y) :
    (nulls X Y).mkQ f = (nulls X Y).mkQ g ↔ Nonempty (Homotopy f g) := by
  change (Submodule.Quotient.mk f : Base X Y) = Submodule.Quotient.mk g ↔ _
  rw [Submodule.Quotient.eq]
  exact Homotopy.equivSubZero.symm.nonempty_congr

variable (X Y)
local notation "U" => tensorActions B X
local notation "V" => tensorActions B Y

def onVertex (e : B →ₐ[A] A) : Z U V →ₗ[A] (X ⟶ Y) where
  toFun z := enter B X ≫ vertex U V ⦋0⦌ z ≫ leave Y e
  map_add' z w := by rw [map_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a z := by rw [map_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

theorem kills : LinearMap.range (segment (scalarBar U V)).moduleCatToCycles ≤
    LinearMap.ker ((nulls X Y).mkQ.comp (onVertex X Y e)) := by
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← (nulls X Y).mkQ.map_zero, base_eq]
  have h := ((atBoundary U V ⦋0⦌ u).compRight (leave Y e)).compLeft (enter B X)
  rw [Limits.zero_comp, Limits.comp_zero] at h
  exact ⟨h⟩

/-- Read a class by evaluation at the vertex using the chosen algebra retraction. -/
def read (e : B →ₐ[A] A) : (scalarBar U V).homology 0 →ₗ[A] Base X Y :=
  ((LinearMap.range (segment (scalarBar U V)).moduleCatToCycles).liftQ
    ((nulls X Y).mkQ.comp (onVertex X Y e)) (kills X Y e)).comp (hIso (scalarBar U V)).hom.hom

variable {X Y}
theorem read_class (x : Family ((cosimplicialFunctor (B := B)).obj X)
    ((cosimplicialFunctor (B := B)).obj Y)) (hx : coordinates x ∈ compatible U V) :
    read X Y e (scalarClass U V x hx) =
      (nulls X Y).mkQ (enter B X ≫ x.app ⦋0⦌ ≫ leave Y e) := by
  have h : vertex U V ⦋0⦌ (scalarCycle U V x hx) = x.app ⦋0⦌ := by
    apply HomologicalComplex.hom_ext
    intro q
    exact diagonal_apply _ q
  unfold read scalarClass
  rw [LinearMap.comp_apply]
  let i := hIso (scalarBar U V)
  have hi (v : (segment (scalarBar U V)).moduleCatHomology) : i.hom.hom (i.inv v) = v :=
    GLCAmitsurAugmentation.apply_comp_eq i.inv_hom_id v
  rw [hi]
  change (nulls X Y).mkQ (enter B X ≫ vertex U V ⦋0⦌ (scalarCycle U V x hx) ≫ leave Y e) = _
  rw [h]

end
end GLCAmitsurBarRetract
