import GLCAmitsurWindowCut

/-! The three adjacent Hom terms determining Hᵈ. Only the inclusion is a chain map. -/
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

theorem three {C D : ZCh A} (f : C ⟶ D) (d : ℤ)
    (h : ∀ e : ℤ, d-1 ≤ e → e ≤ d+1 → IsIso (f.f e)) : QuasiIsoAt f d := by
  rw [quasiIsoAt_iff' f (d-1) d (d+1)
    (ComplexShape.prev_eq' _ (show d-1+1=d by omega)) (ComplexShape.next_eq' _ rfl)]
  haveI := h (d-1) le_rfl (by omega)
  haveI := h d (by omega) (by omega)
  haveI := h (d+1) (by omega) le_rfl
  let g := (shortComplexFunctor' (ModuleCat A) (ComplexShape.up ℤ) (d-1) d (d+1)).map f
  letI : Epi g.τ₁ := inferInstanceAs (Epi (f.f (d-1)))
  letI : IsIso g.τ₂ := inferInstanceAs (IsIso (f.f d))
  letI : Mono g.τ₃ := inferInstanceAs (Mono (f.f (d+1)))
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono g

abbrev restrictHom (b : ℤ) := precompose (R:=A) (G:=Y) (ι X b)

theorem pre_v (b d : ℤ) (x : Cochain X Y d) (m n : ℤ) (e : m+d=n) :
    ((Cochain.ofHom (ι X b)).comp x (zero_add d)).v m n e =
      incl X b m ≫ x.v m n e := by
  rw [Cochain.comp_v _ _ _ m m n (add_zero _) e,Cochain.ofHom_v]
  rfl

theorem window_iso (b a d : ℤ) [Y.IsStrictlyGE a] (h : b+d ≤ a) :
    IsIso ((restrictHom X Y b).f d) := by
  haveI : Mono ((restrictHom X Y b).f d) := by
    rw [ModuleCat.mono_iff_injective]
    intro x y e
    change Cochain X Y d at x y
    change (Cochain.ofHom (ι X b)).comp x (zero_add d) =
      (Cochain.ofHom (ι X b)).comp y (zero_add d) at e
    apply Cochain.ext
    intro m n hm
    by_cases k : b ≤ m
    · have t := congrArg (fun z : Cochain (tail X b) Y d => z.v m n hm) e
      dsimp only at t
      rw [pre_v,pre_v] at t
      have j := congrArg (fun w : term X b m ⟶ Y.X n => take X b m ≫ w) t
      dsimp only at j
      rwa [← Category.assoc,take_incl X b m k,Category.id_comp,
        ← Category.assoc,take_incl X b m k,Category.id_comp] at j
    · exact (Y.isZero_of_isStrictlyGE a n (by omega)).eq_of_tgt _ _
  haveI : Epi ((restrictHom X Y b).f d) := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    change Cochain (tail X b) Y d at x
    let z : Cochain X Y d := Cochain.mk (fun m n e => take X b m ≫ x.v m n e)
    refine ⟨z, ?_⟩
    change (Cochain.ofHom (ι X b)).comp z (zero_add d) = x
    apply Cochain.ext
    intro m n e
    rw [pre_v]
    change incl X b m ≫ (take X b m ≫ x.v m n e) = x.v m n e
    rw [← Category.assoc,incl_take]
    exact Category.id_comp _
  exact isIso_of_mono_of_epi _

theorem window_at (b a d : ℤ) [Y.IsStrictlyGE a] (h : b+d+1 ≤ a) :
    QuasiIsoAt (restrictHom X Y b) d :=
  three _ d fun e _ he => window_iso X Y b a e (by omega)

end GLCAmitsurWindow
