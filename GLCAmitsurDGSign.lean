import GLCAmitsurDGEntry

/-! The matrix truncation retains the Hom differential, including
the odd sign and the bottom target slot. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof GLCFoundations
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurDG
variable {A : Type u} [CommRing A]
variable {L M T U : ZCh A}

theorem parity (d : ℤ) {P Q : ModuleCat.{u} A} (f : P ⟶ Q) :
    (d+1).negOnePow • f = if oddD d then f else -f := by
  by_cases h : d%2 = 1
  · have e : Even (d+1) := ⟨d/2+1, by omega⟩
    simp [Int.negOnePow_even _ e,oddD,h]
  · have e : Odd (d+1) := ⟨d/2, by omega⟩
    simp [Int.negOnePow_odd _ e,oddD,h,Units.smul_def]

theorem target_part [T.IsStrictlyGE 0] {d : ℤ} (x : Cochain L T d)
    (m n : ℕ) (h : (m:ℤ) + (d+1) = n) :
    x.v m ((n:ℤ)-1) (by omega) ≫ T.d ((n:ℤ)-1) n =
    (matrix x).val m (n-1) ≫ (portion T).d (n-1) n := by
  cases n with
  | zero =>
    rw [(T.isZero_of_isStrictlyGE 0 ((↑(0:ℕ):ℤ)-1) (by decide)).eq_of_src
      (T.d _ _) 0, comp_zero, show (portion T).d (0-1) 0 = 0 from
        (portion T).shape _ _ (by decide),comp_zero]
  | succ n =>
    rw [Nat.succ_sub_one,entry x m n (by omega)]
    have e (k : ℤ) (hk : k = n) : x.v m k (by omega) ≫ T.d k (n+1:ℕ) =
        x.v m n (by omega) ≫ (portion T).d n (n+1) := by subst k; rfl
    exact e _ (by omega)

theorem signed [T.IsStrictlyGE 0] (d : ℤ) (x : Cochain L T d) :
    matrix (δ d (d+1) x) = strictStep (portion L) (portion T) d (matrix x) := by
  apply matrix_ext
  intro m n h
  rw [entry _ m n h, δ_v d (d+1) rfl x m n h ((n:ℤ)-1) (↑(m+1:ℕ)) rfl (by omega),
    target_part x m n h, parity]
  change _ = (matrix x).val m (n-1) ≫ (portion T).d (n-1) n +
    (if oddD d then (portion L).d m (m+1) ≫ (matrix x).val (m+1) n
      else -((portion L).d m (m+1) ≫ (matrix x).val (m+1) n))
  rw [entry x (m+1) n (by omega)]
  rfl

def read (L T : ZCh A) [T.IsStrictlyGE 0] :
    linearHomComplex A L T ⟶ strictHom (portion L) (portion T) where
  f d := ModuleCat.ofHom (asMatrix L T d)
  comm' := by
    intro d e h
    change d+1 = e at h
    subst e
    rw [strict_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (signed d x).symm

theorem read_iso (L T : ZCh A) [L.IsStrictlyGE 0] [T.IsStrictlyGE 0] :
    IsIso (read L T) := by
  haveI (d : ℤ) : IsIso ((read L T).f d) := by
    haveI : Mono ((read L T).f d) := (ModuleCat.mono_iff_injective _).mpr (faithful L T d)
    haveI : Epi ((read L T).f d) := (ModuleCat.epi_iff_surjective _).mpr (onto L T d)
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isIso_of_components _

theorem read_natural [T.IsStrictlyGE 0] [U.IsStrictlyGE 0] (f : M ⟶ L) (g : T ⟶ U) :
    (precompose (R := A) f ≫ postcompose g) ≫ read M U =
      read L T ≫ strictChange (restrict f) (restrict g) := by
  apply HomologicalComplex.hom_ext
  intro d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply matrix_ext
  intro m n h
  change (matrix (((Cochain.ofHom f).comp (show Cochain L T d from x)
    (zero_add d)).comp (Cochain.ofHom g) (add_zero d))).val m n =
      f.f m ≫ (matrix (show Cochain L T d from x)).val m n ≫ g.f n
  rw [entry _ m n h,entry _ m n h]
  simp

end GLCAmitsurDG
