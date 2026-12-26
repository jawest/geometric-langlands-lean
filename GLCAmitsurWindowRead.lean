import GLCAmitsurWindowShift

/-! Reading a translated integer Hom in a single degree. Source terms below zero are harmless exactly in the indicated target range. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurWindow
variable {A : Type u} [CommRing A]
variable (X Y : ZCh A)

theorem shift_natural {Z : ZCh A} (f : Z ⟶ X) (k : ℤ) :
    bothShift X Y k ≫ precompose (R:=A) (G:=Y⟦k⟧) (f⟦k⟧') =
      precompose (R:=A) (G:=Y) f ≫ bothShift Z Y k := by
  apply HomologicalComplex.hom_ext
  intro d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Cochain X Y d at x
  change (Cochain.ofHom (f⟦k⟧')).comp ((k*d).negOnePow • x.shift k) (zero_add d) =
    (k*d).negOnePow • ((Cochain.ofHom f).comp x (zero_add d)).shift k
  apply Cochain.ext
  intro i j h
  rw [Cochain.comp_v _ _ _ i i j (add_zero _) h,Cochain.ofHom_v,
      Cochain.units_smul_v,Cochain.units_smul_v,Cochain.shift_v',Cochain.shift_v',
      Cochain.comp_v _ _ _ (i+k) (i+k) (j+k) (add_zero _) (by omega),
      Cochain.ofHom_v,Linear.comp_units_smul]
  rfl

theorem shiftLower (a k : ℤ) [Y.IsStrictlyGE a] (hk : k ≤ a) :
    (Y⟦k⟧).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact Y.isZero_of_isStrictlyGE a (i+k) (by omega)

theorem shiftUpper (N k : ℤ) [X.IsStrictlyLE N] :
    (X⟦k⟧).IsStrictlyLE (N-k) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact X.isZero_of_isStrictlyLE N (i+k) (by omega)

theorem read_at (a k d : ℤ) [Y.IsStrictlyGE a] (hk : k ≤ a) (hd : k+d+1 ≤ a) :
    letI := shiftLower Y a k hk
    QuasiIsoAt (read (X⟦k⟧) (Y⟦k⟧)) d := by
  letI := shiftLower Y a k hk
  apply three
  intro e _ he
  have hi : Function.Injective (asMatrix (X⟦k⟧) (Y⟦k⟧) e) := by
    intro x y t
    change matrix x = matrix y at t
    apply Cochain.ext
    intro m n h
    cases m with
    | negSucc r => exact (Y.isZero_of_isStrictlyGE a (n+k) (by omega)).eq_of_tgt _ _
    | ofNat r =>
      cases n with
      | negSucc s => exact (Y.isZero_of_isStrictlyGE a (Int.negSucc s+k) (by omega)).eq_of_tgt _ _
      | ofNat s =>
        exact (entry x r s h).symm.trans ((congrArg
          (fun z : Mat (X⟦k⟧) (Y⟦k⟧) e => z.val r s) t).trans (entry y r s h))
  haveI : Mono ((read (X⟦k⟧) (Y⟦k⟧)).f e) := (ModuleCat.mono_iff_injective _).mpr hi
  haveI : Epi ((read (X⟦k⟧) (Y⟦k⟧)).f e) :=
    (ModuleCat.epi_iff_surjective _).mpr (onto _ _ _)
  exact isIso_of_mono_of_epi _

end GLCAmitsurWindow
