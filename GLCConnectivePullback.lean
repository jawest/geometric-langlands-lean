import GLCConnectiveFiber

/-!
# Pullback against connective based paths

The shifted identity cone gives an acyclic complex projecting split
surjectively in positive degrees. Inverse Dold–Kan preserves the pullback.
-/

open CategoryTheory CategoryTheory.Limits Preadditive ComplexShape HomologicalComplex
open CochainComplex
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.ConnectiveFiber
open TruncatedHom
variable {R : Type u} [CommRing R]
variable {A B : CochainComplex (ModuleCat.{u} R) ℤ} (p : A ⟶ B)

private def retarget {D E : ChainComplex (ModuleCat.{u} R) ℕ}
    {a b c : D ⟶ E} (h : Homotopy a b) (ha : a = c) (hb : b = 0) : Homotopy c 0 where
  hom := h.hom
  zero := h.zero
  comm i := by rw [← ha, ← hb]; exact h.comm i

def toPath : fiber p ⟶ fiber (𝟙 B) :=
  lift (𝟙 B) (projection p ≫ tr.map p)
    (retarget (null p) (by rw [tr.map_id, Category.comp_id]) rfl)

theorem toPath_projection :
    toPath p ≫ projection (𝟙 B) = projection p ≫ tr.map p := lift_projection _ _ _

theorem toPath_path (i : ℕ) : (toPath p).f i ≫ path (𝟙 B) i = path p i :=
  (lift_path _ _ _ i).trans (null_hom p i)

private def coneLift (s : PullbackCone (tr.map p) (projection (𝟙 B))) :
    s.pt ⟶ fiber p :=
  lift p s.fst (retarget ((null (𝟙 B)).compLeft s.snd)
    (by rw [tr.map_id, Category.comp_id, s.condition]) comp_zero)

private theorem coneLift_fst (s : PullbackCone (tr.map p) (projection (𝟙 B))) :
    coneLift p s ≫ projection p = s.fst := lift_projection _ _ _

private theorem coneLift_path (s : PullbackCone (tr.map p) (projection (𝟙 B))) (i : ℕ) :
    (coneLift p s).f i ≫ path p i = s.snd.f i ≫ path (𝟙 B) i := by
  rw [coneLift, lift_path]
  change s.snd.f i ≫ (null (𝟙 B)).hom i (i + 1) = _
  rw [null_hom]

theorem pullback :
    IsPullback (projection p) (toPath p) (tr.map p) (projection (𝟙 B)) := by
  refine ⟨⟨(toPath_projection p).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (coneLift p) (coneLift_fst p) ?_ ?_⟩⟩
  · intro s
    apply ConnectiveFiber.ext (𝟙 B)
    · rw [Category.assoc, toPath_projection, ← Category.assoc, coneLift_fst, s.condition]
    · intro i
      rw [comp_f, Category.assoc, toPath_path, coneLift_path]
  · intro s m h₁ h₂
    apply ConnectiveFiber.ext p
    · rw [h₁, coneLift_fst]
    · intro i
      rw [coneLift_path, ← h₂, comp_f, Category.assoc, toPath_path]

theorem gamma_pullback :
    IsPullback (Abelian.DoldKan.Γ.map (projection p)) (Abelian.DoldKan.Γ.map (toPath p))
      (Abelian.DoldKan.Γ.map (tr.map p)) (Abelian.DoldKan.Γ.map (projection (𝟙 B))) :=
  by
    haveI : (Abelian.DoldKan.Γ (A := ModuleCat.{u} R)).IsEquivalence :=
      inferInstanceAs (Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).inverse.IsEquivalence
    exact IsPullback.map Abelian.DoldKan.Γ (pullback p)

/-- Positive degrees admit a section with zero homotopy coordinate. -/
def sectionAt (i : ℕ) : (tr.obj A).X (i + 1) ⟶ (fiber p).X (i + 1) :=
  pair p (show -((i + 1 : ℕ) : ℤ) + -1 = -((i + 2 : ℕ) : ℤ) by omega)
    (read A (i + 1)) 0 ≫ (atSucc (raw p) i).inv

theorem sectionAt_projection (i : ℕ) :
    sectionAt p i ≫ (projection p).f (i + 1) = 𝟙 _ := by
  apply (cancel_mono (read A (i + 1))).mp
  rw [Category.assoc, projection, read_map, sectionAt, ← Category.assoc,
    Category.assoc, TruncatedHom.read, TruncatedHom.read, Category.assoc, Iso.inv_hom_id_assoc,
    pair_proj, Category.id_comp]

theorem path_acyclic (B : CochainComplex (ModuleCat.{u} R) ℤ) :
    (fiber (𝟙 B)).Acyclic := by
  intro i
  let e := goodTruncationHomologyIso (raw (𝟙 B)) i ≪≫
    ((homologyFunctor (ModuleCat.{u} R) (up ℤ) 0).shiftIso
      (-1 : ℤ) (-(i : ℤ)) (-(i : ℤ) - 1) (by omega)).app (mappingCone (𝟙 B))
  have h := (quasiIso_iff_mappingCone_acyclic (𝟙 B)).mp (by infer_instance) (-(i : ℤ) - 1)
  rw [exactAt_iff_isZero_homology] at h ⊢
  exact h.of_iso e

end GLCFoundations.ConnectiveFiber
