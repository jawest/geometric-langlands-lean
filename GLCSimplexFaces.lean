import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-! The faces-only simplex category and its actual generation by elementary faces. -/
open CategoryTheory
namespace GLCSimplexFaces
set_option autoImplicit false
set_option warningAsError true
universe u v

structure Faces where
  obj : SimplexCategory

instance : Category Faces where
  Hom x y := {f : x.obj ⟶ y.obj // Mono f}
  id x := ⟨𝟙 x.obj, inferInstance⟩
  comp f g := ⟨f.1 ≫ g.1, by
    haveI := f.2
    haveI := g.2
    infer_instance⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

abbrev level (n : ℕ) : Faces := ⟨SimplexCategory.mk n⟩

def face (n : ℕ) (i : Fin (n+2)) : level n ⟶ level (n+1) :=
  ⟨SimplexCategory.δ i, inferInstance⟩

def inclusion : Faces ⥤ SimplexCategory where
  obj x := x.obj
  map f := f.1

/-- Unlike the generation theorem for all simplex maps, this needs no
degeneracy assumption. The omitted-slot factor is again monic. -/
theorem of_faces (W : MorphismProperty SimplexCategory) [W.IsMultiplicative]
    (h : ∀ (n : ℕ) (i : Fin (n+2)), W (SimplexCategory.δ i))
    {x y : SimplexCategory} (f : x ⟶ y) [Mono f] : W f := by
  induction' x using SimplexCategory.rec with a
  induction' y using SimplexCategory.rec with b
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero (SimplexCategory.le_of_mono (f := f) inferInstance)
    subst a
    rw [SimplexCategory.eq_id_of_mono f]
    exact W.id_mem _
  | succ b ih =>
    by_cases hs : Function.Surjective f.toOrderHom
    · have ha : a = b+1 := le_antisymm
        (SimplexCategory.le_of_mono (f := f) inferInstance)
        (SimplexCategory.le_of_epi (SimplexCategory.epi_iff_surjective.mpr hs))
      subst a
      rw [SimplexCategory.eq_id_of_mono f]
      exact W.id_mem _
    · obtain ⟨i, g, hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hs
      haveI : Mono g := mono_of_mono_fac hg.symm
      rw [hg]
      exact W.comp_mem _ _ (ih g) (h b i)

theorem of_faces_wide (W : MorphismProperty Faces) [W.IsMultiplicative]
    (h : ∀ (n : ℕ) (i : Fin (n+2)), W (face n i))
    {x y : Faces} (f : x ⟶ y) : W f := by
  let P : MorphismProperty SimplexCategory :=
    fun x y f => ∃ hf : Mono f, W (⟨f,hf⟩ : (⟨x⟩ : Faces) ⟶ ⟨y⟩)
  letI : P.IsMultiplicative := {
    id_mem x := ⟨inferInstanceAs (Mono (𝟙 x)), W.id_mem ⟨x⟩⟩
    comp_mem f g hf hg := by
      obtain ⟨hf, hwf⟩ := hf
      obtain ⟨hg, hwg⟩ := hg
      letI : Mono f := hf
      letI : Mono g := hg
      exact ⟨inferInstance, W.comp_mem
        (⟨f,hf⟩ : (⟨_⟩ : Faces) ⟶ ⟨_⟩) ⟨g,hg⟩ hwf hwg⟩ }
  cases x
  cases y
  letI : Mono f.1 := f.2
  obtain ⟨_, hw⟩ := of_faces P (fun n i => ⟨inferInstanceAs (Mono (SimplexCategory.δ i)), h n i⟩) f.1
  exact hw

/-- To construct a strict natural transformation of faces-only diagrams,
it suffices to check the elementary coface squares. -/
def natTransOfFaces {D : Type u} [Category.{v} D] {F G : Faces ⥤ D}
    (app : ∀ x, F.obj x ⟶ G.obj x)
    (h : ∀ (n : ℕ) (i : Fin (n+2)),
       F.map (face n i) ≫ app (level (n+1)) = app (level n) ≫ G.map (face n i)) :
    F ⟶ G where
  app := app
  naturality _ _ f := of_faces_wide (MorphismProperty.naturalityProperty app) h f

end GLCSimplexFaces
