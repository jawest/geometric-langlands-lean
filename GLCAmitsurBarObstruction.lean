import GLCAmitsurBarVertex

/-! The first obstruction to extending a semilinear two-skeleton.
Take the alternating face of the pair entries and divide by genuine
semilinear degree −3 boundaries along the composite. -/
open CategoryTheory Simplicial
namespace GLCAmitsurBarObstruction
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarClass GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {D E : SimplexCategory ⥤ Complex A} (R : Actions B D) (S : Actions B E)
variable {i j k l : SimplexCategory} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l)

/-- Only the supported degree −2 entries are read. -/
abbrev Row (X Y : Complex A) := ∀ q : ℕ, X.X (q+2) ⟶ Y.X q

def row (X Y : Complex A) : Entries X Y →ₗ[A] Row X Y where
  toFun r q := r (q+2) q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def thirds (f : i ⟶ l) : Submodule A (Entries (D.obj i) (E.obj l)) where
  carrier := { r | r ∈ along R S f ∧ ∀ m n, n+3 ≠ m → r m n = 0 }
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,zx⟩ ⟨hy,zy⟩
    refine ⟨Submodule.add_mem _ hx hy, ?_⟩
    intro m n h
    simp [zx m n h,zy m n h]
  smul_mem' := by
    rintro d x ⟨hx,zx⟩
    refine ⟨Submodule.smul_mem _ d hx, ?_⟩
    intro m n h
    simp [zx m n h]

def boundaries (f : i ⟶ l) : Submodule A (Row (D.obj i) (E.obj l)) :=
  (thirds R S f).map ((row _ _).comp (vertical true))

/-- This quotient detects solvability. We do not identify the entire quotient
with cohomology, since arbitrary rows need not be closed. -/
abbrev Ob (f : i ⟶ l) := Row (D.obj i) (E.obj l) ⧸ boundaries R S f

theorem hTwo_along {x : Raw D E} (h : x ∈ compatible R S) :
    hTwo a b c D E x.2.2 ∈ along R S (a ≫ b ≫ c) := by
  have h₁ := along_pre R S a (b ≫ c) (h.2.2 _ _ _ b c)
  have h₂ := h.2.2 _ _ _ (a ≫ b) c
  have h₃ := h.2.2 _ _ _ a (b ≫ c)
  have h₄ := along_post R S (a ≫ b) c (h.2.2 _ _ _ a b)
  rw [Category.assoc] at h₂ h₄
  let V := along R S (a ≫ b ≫ c)
  exact V.sub_mem (V.add_mem (V.sub_mem h₁ h₂) h₃) h₄

theorem hTwo_thirds (u : layer R S (-1)) :
    hTwo a b c D E u.val.val.2.2 ∈ thirds R S (a ≫ b ≫ c) := by
  refine ⟨hTwo_along R S a b c (x := u.val.val) u.property, ?_⟩
  intro m n hn
  have hz : ∀ i j k a b, u.val.val.2.2 i j k a b m n = 0 :=
    fun _ _ _ _ _ => u.val.property.2.2.1 _ _ _ _ _ m n (by omega)
  simp [hTwo, pre, post, hz]

def faceRow : Z R S →ₗ[A] Row (D.obj i) (E.obj l) where
  toFun z := row _ _ (hTwo a b c D E (forgetCycle R S z).val.val.2.2)
  map_add' z w := by
    change row _ _ (hTwo a b c D E ((forgetCycle R S z).val.val.2.2 +
      (forgetCycle R S w).val.val.2.2)) = _
    rw [map_add, map_add]
  map_smul' r z := by
    change row _ _ (hTwo a b c D E (r • (forgetCycle R S z).val.val.2.2)) = _
    rw [map_smul, map_smul, RingHom.id_apply]

theorem kills_boundaries :
    LinearMap.range (segment (scalarBar R S)).moduleCatToCycles ≤
    LinearMap.ker ((boundaries R S (a ≫ b ≫ c)).mkQ.comp (faceRow R S a b c)) := by
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  let w : layer R S (-1) := u
  change row _ _ (hTwo a b c D E (delta D E (-1) w.val).val.2.2) ∈ _
  rw [hTwo_delta]
  exact ⟨_, hTwo_thirds R S a b c w, rfl⟩

/-- A linear obstruction on actual H⁰, independent of all three columns
of a change by a total boundary. -/
def obstruction : (scalarBar R S).homology 0 →ₗ[A] Ob R S (a ≫ b ≫ c) :=
  ((LinearMap.range (segment (scalarBar R S)).moduleCatToCycles).liftQ
    ((boundaries R S (a ≫ b ≫ c)).mkQ.comp (faceRow R S a b c))
      (kills_boundaries R S a b c)).comp (hIso (scalarBar R S)).hom.hom

variable (x : Family D E) (hx : coordinates x ∈ compatible R S)

theorem on_class :
    obstruction R S a b c (scalarClass R S x hx) =
      (boundaries R S (a ≫ b ≫ c)).mkQ (row _ _ (defect x.binary a b c)) := by
  unfold obstruction scalarClass
  rw [LinearMap.comp_apply]
  let e := hIso (scalarBar R S)
  have he (v : (segment (scalarBar R S)).moduleCatHomology) : e.hom.hom (e.inv v) = v :=
    GLCAmitsurAugmentation.apply_comp_eq e.inv_hom_id v
  rw [he]
  rfl

/-- The zero test retains the full chosen degree −3 cell, including its scalar law. -/
theorem zero_iff : obstruction R S a b c (scalarClass R S x hx) = 0 ↔
    ∃ t : Tetrahedron x.binary a b c, t.hom ∈ along R S (a ≫ b ≫ c) := by
  rw [on_class, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  constructor
  · rintro ⟨r,⟨hr,hz⟩,he⟩
    exact ⟨⟨r,hz,fun q => (congrFun he q).symm⟩,hr⟩
  · rintro ⟨t,ht⟩
    exact ⟨t.hom,⟨ht,t.zero⟩,funext fun q => (t.comm q).symm⟩

end
end GLCAmitsurBarObstruction
