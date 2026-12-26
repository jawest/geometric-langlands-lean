import GLCAmitsurRoofWord

/-! Degree −1 of the resolved strict complex. Its cycles have a single
possible entry. The two terms of the odd differential give independent
equations, and there is no degree −2 boundary. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace GLCAmitsurShift
open GLCAmitsurRoof GLCAmitsurWord GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  DerivedCategory
attribute [local instance] HasDerivedCategory.standard
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
variable {A : Type u} [CommRing A]
variable {U V : ModuleCat.{u} A} (a : U ⟶ V)

variable (T : ZCh A)


abbrev strict := strictHom (portion (P a)) (portion T)
abbrev part (d : ℤ) := strictPart (portion (P a)) (portion T) d
abbrev closed := LinearMap.ker (strictStep (portion (P a)) (portion T) (-1))

def slots : Submodule A (V ⟶ T.X 0) where
  carrier := {v | a ≫ v = 0 ∧ v ≫ T.d 0 1 = 0}
  zero_mem' := ⟨comp_zero, zero_comp⟩
  add_mem' := by
    rintro x y ⟨s,t⟩ ⟨u,v⟩
    simp [Preadditive.comp_add, Preadditive.add_comp, s,t,u,v]
  smul_mem' := by
    rintro c x ⟨s,t⟩
    simp [Linear.comp_smul, Linear.smul_comp, s,t]

theorem outside (m : ℕ) (h : 1 < m) : IsZero ((portion (P a)).X m) :=
  isZero_double_X a r01 (m : ℤ) (by omega) (by omega)

theorem lower_zero (d : ℤ) (hd : d < -1) (x : part a T d) : x = 0 := by
  apply Subtype.ext
  funext m n
  by_cases h : 1 < m
  · exact (outside a m h).eq_of_src _ _
  · exact (show Supported d x.val from x.property) m n (by omega)

theorem no_boundary : (strict a T).d (-2) (-1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h : x = 0 := lower_zero a T (-2) (by decide) x
  rw [h, map_zero]
  rfl

def cycleIso : (strict a T).homology (-1) ≅ ModuleCat.of A (closed a T) :=
  ((strict a T).isoHomologyπ (-2) (-1) (ComplexShape.prev_eq' _ (by decide))
    (no_boundary a T)).symm ≪≫
  (strict a T).cyclesIsoSc' (-2) (-1) 0 (ComplexShape.prev_eq' _ (by decide))
    (ComplexShape.next_eq' _ (by decide)) ≪≫
  ((strict a T).sc' (-2) (-1) 0).moduleCatCyclesIso ≪≫
  eqToIso (by
    change ModuleCat.of A (LinearMap.ker ((strict a T).d (-1) (-1+1)).hom) = _
    rw [strict, strict_d]
    rfl)

def readEntry (x : part a T (-1)) : V ⟶ T.X 0 := (e₁ a).inv ≫ x.val 1 0

theorem read_eq (x : part a T (-1)) :
    (e₁ a).hom ≫ readEntry a T x = x.val 1 0 := by
  rw [readEntry, Iso.hom_inv_id_assoc]

theorem closed_iff (x : part a T (-1)) :
    x ∈ closed a T ↔ readEntry a T x ∈ slots a T := by
  have l : vertical true x.val 0 0 = (e₀ a).hom ≫ a ≫ readEntry a T x := by
    have z : x.val 0 0 = 0 := (show Supported (-1) x.val from x.property) 0 0 (by decide)
    change x.val 0 0 ≫ (portion T).d 0 0 + (portion (P a)).d 0 1 ≫ x.val 1 0 = _
    have e : (portion (P a)).d 0 1 = (P a).d 0 1 := rfl
    rw [e,z, zero_comp, zero_add, read_d, Category.assoc, Category.assoc]; rfl
  have r : vertical true x.val 1 1 = (e₁ a).hom ≫ readEntry a T x ≫ T.d 0 1 := by
    have z : x.val 2 1 = 0 := (outside a 2 (by decide)).eq_of_src _ _
    change x.val 1 0 ≫ (portion T).d 0 1 + (portion (P a)).d 1 2 ≫ x.val 2 1 = _
    rw [z, comp_zero, add_zero, ← Category.assoc, read_eq]; rfl
  rw [closed, LinearMap.mem_ker, Subtype.ext_iff]
  change vertical true x.val = 0 ↔ _
  constructor
  · intro z
    constructor
    · rw [← cancel_epi (e₀ a).hom, ← l, z, comp_zero]
      rfl
    · rw [← cancel_epi (e₁ a).hom, ← r, z, comp_zero]
      rfl
  · rintro ⟨h,k⟩
    funext m n
    by_cases e : m = n
    · subst n
      by_cases u : 1 < m
      · exact (outside a m u).eq_of_src _ _
      have b : m = 0 ∨ m = 1 := by omega
      rcases b with rfl | rfl
      · rw [l,h,comp_zero]; rfl
      · rw [r,k,comp_zero]; rfl
    · exact vert_support true (show Supported (-1) x.val from x.property) m n (by omega)

def writeEntry (v : V ⟶ T.X 0) : part a T (-1) :=
  ⟨fun m n => if h : m = 1 ∧ n = 0 then
    eqToHom (congrArg (portion (P a)).X h.1) ≫ (e₁ a).hom ≫ v ≫
      eqToHom (congrArg (portion T).X h.2.symm) else 0, by
      intro m n e; exact dif_neg (by omega)⟩

theorem read_write (v : V ⟶ T.X 0) : readEntry a T (writeEntry a T v) = v := by
  simp [readEntry, writeEntry]

theorem write_read (x : part a T (-1)) : writeEntry a T (readEntry a T x) = x := by
  apply Subtype.ext
  funext m n
  by_cases h : 1 < m
  · exact (outside a m h).eq_of_src _ _
  by_cases e : m = 1 ∧ n = 0
  · obtain ⟨rfl,rfl⟩ := e
    simp [writeEntry, read_eq]
  · exact (dif_neg e).trans ((show Supported (-1) x.val from x.property) m n (by omega)).symm

def readCycles : closed a T ≃ₗ[A] slots a T where
  toFun x := ⟨readEntry a T x.val, (closed_iff a T _).mp x.property⟩
  invFun v := ⟨writeEntry a T v.val, (closed_iff a T _).mpr (by rw [read_write]; exact v.property)⟩
  left_inv x := Subtype.ext (write_read a T x.val)
  right_inv v := Subtype.ext (read_write a T v.val)
  map_add' x y := by
    apply Subtype.ext
    exact Preadditive.comp_add _ _ _ (e₁ a).inv (x.val.val 1 0) (y.val.val 1 0)
  map_smul' c x := by
    apply Subtype.ext
    exact Linear.comp_smul _ _ _ (e₁ a).inv c (x.val.val 1 0)

end
end GLCAmitsurShift
