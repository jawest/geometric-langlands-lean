import GLCAmitsurAllDerived

/-! Naturality and invariance for the actual normalized chain map.
No identification of higher topological homotopy groups is used. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurAll
variable {A : Type u} [CommRing A]
open GLCAmitsurLong
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {L M T : ZCh A} {n : ℕ} {B : Type u} [CommRing B] [Algebra A B]
    (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h : Gap T (n+1))
    [L.IsStrictlyGE 0] (N : ℤ) [L.IsStrictlyLE N] (p : ∀ i, Projective (L.X i))
    [M.IsStrictlyGE 0] (N' : ℤ) [M.IsStrictlyLE N'] (p' : ∀ i, Projective (M.X i))
    (r : L ⟶ M)

abbrev chain (r : L ⟶ M) (T : ZCh A) (B : Type u) [CommRing B] [Algebra A B] :
    normalized M T B ⟶ normalized L T B :=
  Abelian.DoldKan.N.map (GLCAmitsurLong.pre r T B)

theorem comparison_natural (x : (normalized M T B).homology n) :
    comparison ε hε h N p (homologyMap (chain r T B) n x) =
      Q.map r ≫ comparison ε hε h N' p' x := by
  obtain ⟨f,rfl⟩ := onto ε hε h.shorter x
  rw [chain,represent_natural,comparison_apply,comparison_apply,Q.map_comp,Category.assoc]

theorem resolved_natural {S : ZCh A} (s : L ⟶ S) (t : M ⟶ S) [QuasiIso s] [QuasiIso t]
    (e : Q.map r ≫ Q.map t = Q.map s) (x : (normalized M T B).homology n) :
    resolved ε hε h N p s (homologyMap (chain r T B) n x) =
      resolved ε hε h N' p' t x := by
  change inv (Q.map s) ≫ comparison ε hε h N p (homologyMap (chain r T B) n x) =
    inv (Q.map t) ≫ comparison ε hε h N' p' x
  rw [comparison_natural ε hε h N p N' p',← cancel_epi (Q.map s),
    IsIso.hom_inv_id_assoc,← e,Category.assoc,IsIso.hom_inv_id_assoc]

include ε hε h N p N' p' in
theorem at_degree [QuasiIso r] : QuasiIsoAt (chain r T B) n := by
  have bij : Function.Bijective (homologyMap (chain r T B) n) := by
    constructor
    · intro x y e
      apply (comparison ε hε h N' p').injective
      rw [← cancel_epi (Q.map r), ← comparison_natural ε hε h N p N' p',
        ← comparison_natural ε hε h N p N' p', e]
    · intro x
      let y := inv (Q.map r) ≫ comparison ε hε h N p x
      refine ⟨(comparison ε hε h N' p').symm y, ?_⟩
      apply (comparison ε hε h N p).injective
      rw [comparison_natural ε hε h N p N' p', AddEquiv.apply_symm_apply]
      exact IsIso.hom_inv_id_assoc (Q.map r) _
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let f := homologyMap (chain r T B) n
  haveI : Mono f := (ModuleCat.mono_iff_injective f).mpr bij.1
  haveI : Epi f := (ModuleCat.epi_iff_surjective f).mpr bij.2
  exact isIso_of_mono_of_epi f

include ε hε N p N' p' in
theorem invariant [T.IsStrictlyGE 0] [QuasiIso r] : QuasiIso (chain r T B) := by
  rw [quasiIso_iff]
  intro n
  exact at_degree ε hε (of_connective T (n+1)) N p N' p' r

end GLCAmitsurAll
