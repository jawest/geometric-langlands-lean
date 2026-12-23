import GLCFaceWordComplement
import GLCSimplexFaces

/-! An elementary coface system extends to the actual faces-only
category, not just to freely generated coface words. -/
open CategoryTheory
namespace GLCFaceWordPresentation
open GLCFaceWordNormal GLCFaceWordComplement GLCSimplexFaces
universe u v
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem exists_word {n m : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) [Mono f] :
    ∃ w : Word n m, eval simplex w = f := by
  induction m with
  | zero =>
    have hn := Nat.eq_zero_of_le_zero (SimplexCategory.le_of_mono (f := f) inferInstance)
    subst n
    exact ⟨.nil 0, (SimplexCategory.eq_id_of_mono f).symm⟩
  | succ m ih =>
    by_cases hs : Function.Surjective f.toOrderHom
    · have hn : n = m+1 := le_antisymm (SimplexCategory.le_of_mono (f := f) inferInstance)
        (SimplexCategory.le_of_epi (SimplexCategory.epi_iff_surjective.mpr hs))
      subst n
      exact ⟨.nil _, (SimplexCategory.eq_id_of_mono f).symm⟩
    · obtain ⟨i,g,hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hs
      haveI : Mono g := mono_of_mono_fac hg.symm
      obtain ⟨w,hw⟩ := ih g
      refine ⟨append w (.cons i (.nil _)), ?_⟩
      rw [eval_append, hw, hg]
      simp [eval, simplex]

def chosenWord {n m : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) [Mono f] : Word n m :=
  (exists_word f).choose

theorem chosenWord_read {n m : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) [Mono f] :
    eval simplex (chosenWord f) = f := (exists_word f).choose_spec

variable {C : Type u} [Category.{v} C] (X : System C)

def chosenMap {n m : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) [Mono f] :
    X.obj n ⟶ X.obj m := eval X (chosenWord f)

theorem chosenMap_eval {n m : ℕ} (w : Word n m)
    (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) [Mono f] (h : eval simplex w = f) :
    chosenMap X f = eval X w :=
  eval_wellDefined X _ _ ((chosenWord_read f).trans h.symm)

theorem chosenMap_id (n : ℕ) : chosenMap X (𝟙 (SimplexCategory.mk n)) = 𝟙 (X.obj n) :=
  chosenMap_eval X (.nil n) _ rfl

theorem chosenMap_comp {n m p : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk p) [Mono f] [Mono g] :
    chosenMap X (f ≫ g) = chosenMap X f ≫ chosenMap X g := by
  calc
    _ = eval X (append (chosenWord f) (chosenWord g)) := by
      apply chosenMap_eval
      rw [eval_append, chosenWord_read, chosenWord_read]
    _ = _ := eval_append X _ _

theorem chosenMap_face (n : ℕ) (i : Fin (n+2)) :
    chosenMap X (SimplexCategory.δ i) = X.face n i := by
  rw [chosenMap_eval X (.cons i (.nil _))]
  · simp [eval]
  · simp [eval, simplex]

theorem mk_len (x : SimplexCategory) : SimplexCategory.mk x.len = x := by
  induction x using SimplexCategory.rec
  rfl

def reindex {i j : Faces} (f : i ⟶ j) :
    SimplexCategory.mk i.obj.len ⟶ SimplexCategory.mk j.obj.len :=
  eqToHom (mk_len i.obj) ≫ f.val ≫ eqToHom (mk_len j.obj).symm

instance {i j : Faces} (f : i ⟶ j) : Mono (reindex f) := by
  haveI : Mono f.val := f.property
  unfold reindex
  infer_instance

theorem reindex_id (i : Faces) : reindex (𝟙 i) = 𝟙 _ := by
  change eqToHom (mk_len i.obj) ≫ 𝟙 _ ≫ eqToHom (mk_len i.obj).symm = _
  simp

theorem reindex_comp {i j k : Faces} (f : i ⟶ j) (g : j ⟶ k) :
    reindex (f ≫ g) = reindex f ≫ reindex g := by
  change eqToHom (mk_len i.obj) ≫ (f.val ≫ g.val) ≫ eqToHom (mk_len k.obj).symm =
    (eqToHom (mk_len i.obj) ≫ f.val ≫ eqToHom (mk_len j.obj).symm) ≫
      eqToHom (mk_len j.obj) ≫ g.val ≫ eqToHom (mk_len k.obj).symm
  simp

theorem reindex_face (n : ℕ) (i : Fin (n+2)) :
    reindex (GLCSimplexFaces.face n i) = SimplexCategory.δ i := by
  change eqToHom (mk_len (SimplexCategory.mk n)) ≫ SimplexCategory.δ i ≫
    eqToHom (mk_len (SimplexCategory.mk (n+1))).symm = _
  simp only [show mk_len (SimplexCategory.mk n) = rfl from Subsingleton.elim _ _,
    show mk_len (SimplexCategory.mk (n+1)) = rfl from Subsingleton.elim _ _,
    eqToHom_refl, Category.id_comp, Category.comp_id]

def presentation : Faces ⥤ C where
  obj i := X.obj i.obj.len
  map f := chosenMap X (reindex f)
  map_id i := chosenMap_eval X (.nil _) _ (reindex_id i).symm
  map_comp f g := by
    refine (chosenMap_eval X (append (chosenWord (reindex f)) (chosenWord (reindex g))) _ ?_).trans
      (eval_append X _ _)
    rw [eval_append, chosenWord_read, chosenWord_read, reindex_comp]

theorem presentation_face (n : ℕ) (i : Fin (n+2)) :
    (presentation X).map (GLCSimplexFaces.face n i) = X.face n i := by
  change chosenMap X (reindex (GLCSimplexFaces.face n i)) = _
  refine (chosenMap_eval X (.cons i (.nil _)) _ ?_).trans ?_
  · rw [reindex_face]
    simp [eval, simplex]
  · simp [eval]

end
end GLCFaceWordPresentation
