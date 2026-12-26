import GLCAmitsurIterate
import GLCAmitsurLongLoop

/-! From maps into an iterated shift to normalized homology of the actual
simplicial word module. This step uses no projectivity assumption. -/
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
open GLCAmitsurBounded
variable {L M T : ZCh A} {n : ℕ} {B : Type u} [CommRing B] [Algebra A B]
  (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h : Gap T n)

def encode (L : ZCh A) (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h : Gap T n) :
    (strict L (tower T n)).homology 0 ≅ (normalized L T B).homology n :=
  iterate L T n h ≪≫
    cohomologyIso (portion L) (portion T) ε hε (-(n:ℤ)) ≪≫
    (normalization L T B n).symm

theorem encode_natural (r : L ⟶ M) :
    (encode M ε hε h).hom ≫ homologyMap (Abelian.DoldKan.N.map (GLCAmitsurLong.pre r T B)) n =
    homologyMap (act r (tower T n)) 0 ≫ (encode L ε hε h).hom := by
  have square : homologyMap (inclusion (portion M) (portion T) B) (-(n:ℤ)) ≫
      homologyMap (preWords r T B) (-(n:ℤ)) =
      homologyMap (act r T) (-(n:ℤ)) ≫
      homologyMap (inclusion (portion L) (portion T) B) (-(n:ℤ)) := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun f => homologyMap f (-(n:ℤ)))
      (inclusion_natural (restrict r) (𝟙 (portion T)) B)
  rw [← cancel_mono (normalization L T B n).hom, Category.assoc, pre_normalization]
  dsimp only [encode, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  change (iterate M T n h).hom ≫ homologyMap (inclusion (portion M) (portion T) B) (-(n:ℤ)) ≫
    _ = _ ≫ (iterate L T n h).hom ≫ homologyMap (inclusion (portion L) (portion T) B) (-(n:ℤ))
  rw [square, ← Category.assoc, ← iterate_natural, Category.assoc]

def represent (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h : Gap T n) (f : L ⟶ tower T n) :
    (normalized L T B).homology n :=
  (encode L ε hε h).hom (strictClass (restrict f))

theorem read (f : L ⟶ tower T n) :
    (encode L ε hε h).inv (represent ε hε h f) = strictClass (restrict f) :=
  cancel_inv (encode L ε hε h).symm (strictClass (restrict f))

theorem onto [L.IsStrictlyGE 0] : Function.Surjective (represent (L := L) ε hε h) := by
  intro x
  obtain ⟨f,hf⟩ := strict_surjective (X := portion L) (Y := portion (tower T n))
    ((encode L ε hε h).inv x)
  refine ⟨prolong f,?_⟩
  apply (ModuleCat.mono_iff_injective (encode L ε hε h).inv).mp inferInstance
  rw [read,restrict_prolong,hf]

theorem represent_natural (r : L ⟶ M) (f : M ⟶ tower T n) :
    homologyMap (Abelian.DoldKan.N.map (GLCAmitsurLong.pre r T B)) n (represent ε hε h f) =
      represent ε hε h (r ≫ f) := by
  rw [represent,represent,GLCAmitsurAugmentation.apply_comp_eq_comp
    (encode_natural ε hε h r),strict_natural]

theorem represent_eq [L.IsStrictlyGE 0] (g : Gap T (n+1)) (a b : L ⟶ tower T n) :
    represent ε hε g.shorter a = represent ε hε g.shorter b ↔ Nonempty (Homotopy a b) := by
  rw [represent, represent,
    ((ModuleCat.mono_iff_injective (encode L ε hε g.shorter).hom).mp inferInstance).eq_iff,
    strict_eq, tracks a b (tower_below g)]

end GLCAmitsurAll
