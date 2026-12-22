import GLCFirstQuadrantCoordinates

/-! Signed finite-diagonal totalization transports horizontal chain homotopies. -/
open CategoryTheory CategoryTheory.Limits
namespace GLCFirstQuadrantTotalHomotopy
open GLCFirstQuadrantCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {K L : HomologicalComplex₂ (ModuleCat.{u} A) up up} {f g : K ⟶ L}
variable (h : Homotopy f g)
local notation "T" => K.total up
local notation "S" => L.total up

/-- Lower the horizontal coordinate of a total diagonal. -/
def lowerSummand (n p q : ℕ) (e : p+q=n+1) : (K.X p).X q ⟶ (S).X n :=
  match p with
  | 0 => 0
  | p+1 => (h.hom (p+1) p).f q ≫ L.ιTotal up p q n (by change p+q=n; omega)

def lowerOne (n : ℕ) : (T).X (n+1) ⟶ (S).X n :=
  K.totalDesc (lowerSummand h n)

theorem ι_lower_zero (q n : ℕ) (e : 0+q=n+1) :
    K.ιTotal up 0 q (n+1) e ≫ lowerOne h n = 0 := by
  rw [lowerOne, HomologicalComplex₂.ι_totalDesc]
  rfl

theorem ι_lower_succ (p q n : ℕ) (e : p+1+q=n+1) :
    K.ιTotal up (p+1) q (n+1) e ≫ lowerOne h n =
      (h.hom (p+1) p).f q ≫ L.ιTotal up p q n (by change p+q=n; omega) := by
  rw [lowerOne, HomologicalComplex₂.ι_totalDesc]
  rfl

theorem horizontal_zero (q : ℕ) :
    (f.f 0).f q = (K.d 0 1).f q ≫ (h.hom 1 0).f q + (g.f 0).f q := by
  have he := h.comm 0
  rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, add_zero] at he
  simpa only [map_add, HomologicalComplex.comp_f] using
    congrArg (HomologicalComplex.Hom.fAddMonoidHom q) he

theorem horizontal_succ (p q : ℕ) :
    (f.f (p+1)).f q = (K.d (p+1) (p+2)).f q ≫ (h.hom (p+2) (p+1)).f q +
      (h.hom (p+1) p).f q ≫ (L.d p (p+1)).f q + (g.f (p+1)).f q := by
  have he := h.comm (p+1)
  rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex] at he
  simpa only [map_add, HomologicalComplex.comp_f] using
    congrArg (HomologicalComplex.Hom.fAddMonoidHom q) he

theorem comm_zero :
    (HomologicalComplex₂.total.map f up).f 0 =
      (T).d 0 1 ≫ lowerOne h 0 + (HomologicalComplex₂.total.map g up).f 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=0 at e
  obtain rfl : p=0 := by omega
  obtain rfl : q=0 := by omega
  rw [Preadditive.comp_add, HomologicalComplex₂.ιTotal_map,
    HomologicalComplex₂.ιTotal_map, ← Category.assoc, differential_from,
    Preadditive.add_comp, Category.assoc, ι_lower_succ,
    Linear.units_smul_comp, Category.assoc, ι_lower_zero,
    Limits.comp_zero, smul_zero, add_zero, horizontal_zero,
    Preadditive.add_comp, Category.assoc]

theorem comm_succ (n : ℕ) :
    (HomologicalComplex₂.total.map f up).f (n+1) =
      (T).d (n+1) (n+2) ≫ lowerOne h (n+1) +
        lowerOne h n ≫ (S).d n (n+1) + (HomologicalComplex₂.total.map g up).f (n+1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q e
  change p+q=n+1 at e
  rw [Preadditive.comp_add, Preadditive.comp_add, HomologicalComplex₂.ιTotal_map,
    HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc, differential_from,
    Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc]
  cases p with
  | zero =>
    have eq : q=n+1 := by omega
    subst q
    rw [ι_lower_succ h 0 (n+1) (n+1) (by omega), ι_lower_zero h (n+2) (n+1) (by omega),
      ι_lower_zero h (n+1) n (by omega), Limits.zero_comp, Limits.comp_zero, smul_zero,
      add_zero, add_zero, horizontal_zero, Preadditive.add_comp, Category.assoc]
  | succ p =>
    have eq : n=p+q := by omega
    subst n
    rw [ι_lower_succ h (p+1) q (p+q+1) (by omega),
      ι_lower_succ h p (q+1) (p+q+1) (by omega),
      ι_lower_succ h p q (p+q) (by omega), Category.assoc, differential_from,
      Preadditive.comp_add, Linear.comp_units_smul, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← (h.hom (p+1) p).comm q (q+1),
      pow_succ', mul_smul, Units.neg_smul, one_smul, horizontal_succ]
    simp only [Preadditive.add_comp, Category.assoc, Linear.units_smul_comp]
    abel

def totalHom (i j : ℕ) : (T).X i ⟶ (S).X j :=
  if e : j+1=i then eqToHom (congrArg (T).X e.symm) ≫ lowerOne h j else 0

theorem totalHom_read (n : ℕ) : totalHom h (n+1) n = lowerOne h n := by
  simp [totalHom]

/-- The genuine signed total homotopy. -/
def totalHomotopy :
    Homotopy (HomologicalComplex₂.total.map f up) (HomologicalComplex₂.total.map g up) where
  hom := totalHom h
  zero i j e := by
    change ¬j+1=i at e
    simp [totalHom,e]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, Homotopy.dNext_cochainComplex, totalHom_read, add_zero]
      exact comm_zero h
    | succ n =>
      rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex,
        totalHom_read,totalHom_read]
      exact comm_succ h n

/-- Horizontal homotopy equivalences induce homotopy equivalences of the signed totals. -/
def totalHomotopyEquiv (e : HomotopyEquiv K L) : HomotopyEquiv T S where
  hom := HomologicalComplex₂.total.map e.hom up
  inv := HomologicalComplex₂.total.map e.inv up
  homotopyHomInvId := by
    let F := HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up
    have h := totalHomotopy e.homotopyHomInvId
    change Homotopy (F.map (e.hom ≫ e.inv)) (F.map (𝟙 K)) at h
    rw [Functor.map_comp, F.map_id K] at h
    exact h
  homotopyInvHomId := by
    let F := HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up
    have h := totalHomotopy e.homotopyInvHomId
    change Homotopy (F.map (e.inv ≫ e.hom)) (F.map (𝟙 L)) at h
    rw [Functor.map_comp, F.map_id L] at h
    exact h

end
end GLCFirstQuadrantTotalHomotopy
