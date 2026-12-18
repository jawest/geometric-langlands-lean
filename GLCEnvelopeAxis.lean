import GLCEnvelopeProject
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {X Y A : Ch k}

abbrev axis (a : Label X) : Stage X := generated {vector a}
abbrev F (X : Ch k) (a : Label X) := obj (axis a)
abbrev slot (a : Label X) := inc (axis a)

theorem member (a : Label X) : (vector a).2 ∈ (axis a).W (vector a).1 :=
  contains (s := {vector a}) (Finset.mem_singleton_self _)

theorem vector_ne (a : Label X) : (vector a).2 ≠ 0 := by
  rcases a with ⟨i,j|j⟩
  · change unitH X i (bH X i j) ≠ 0
    intro h
    have e : ((fieldCohomologyModelProjection X).f i).hom (unitH X i (bH X i j)) =
        bH X i j := by
      change ((fieldCohomologyModelMap X ≫ fieldCohomologyModelProjection X).f i).hom _ = _
      rw [fieldCohomologyModelMap_projection];rfl
    rw [h,map_zero] at e
    exact (bH X i).ne_zero j e.symm
  exact fun h => (bU X i).ne_zero j (Subtype.ext h)

theorem on_axis (a : Label X) (f : X ⟶ Y) (T : ∀ i, Submodule k (Y.X i))
    (hT : ∀ i j, ∀ x ∈ T i, (Y.d i j).hom x ∈ T j)
    (h : (f.f (vector a).1).hom (vector a).2 ∈ T (vector a).1) :
    ∀ i, ∀ x ∈ (axis a).W i, (f.f i).hom x ∈ T i := by
  intro i
  suffices (axis a).W i ≤ (T i).comap (f.f i).hom from fun _ hx => this hx
  apply Submodule.span_le.mpr
  rintro x (hx | ⟨v,hv,e⟩)
  · have g (v : VectorAt X) (e : v = vector a) :
        (f.f v.1).hom v.2 ∈ T v.1 := e.symm ▸ h
    exact g ⟨i,x⟩ (Finset.mem_singleton.mp hx)
  obtain rfl := Finset.mem_singleton.mp hv
  have u (v : VectorAt X) (r : deriv (vector a) = v) :
      (f.f v.1).hom v.2 ∈ T v.1 := by
    subst v
    let j := (vector a).1
    change (X.d j (j+1) ≫ f.f (j+1)).hom (vector a).2 ∈ T (j+1)
    rw [← f.comm]
    exact hT _ _ _ h
  exact u ⟨i,x⟩ e

theorem slot_select (a b : Label X) :
    slot b ≫ select a = if a = b then slot b else 0 := by
  have p (f : X ⟶ X) (h : (f.f (vector b).1).hom (vector b).2 = 0) :
      slot b ≫ f = 0 := by
    have r := on_axis b f (fun _ => ⊥) (by
      intro i j x hx
      rw [show x = 0 by simpa using hx,map_zero]
      exact zero_mem _) (by simpa using h)
    ext1 i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Submodule.mem_bot _).mp (r i x.val x.property)
  split
  next e =>
    have h : slot b ≫ (select a - 𝟙 X) = 0 :=
      p _ (by
        change ((select a).f _).hom _ - (vector b).2 = 0
        rw [select_on,if_pos e,sub_self])
    rwa [Preadditive.comp_sub,comp_id,sub_eq_zero] at h
  next e => exact p _ ((select_on a b).trans (if_neg e))

def coord (X : Ch k) : Finset (Label X) →o Stage X where
  toFun s := s.sup axis
  monotone' _ _ h := Finset.sup_mono h

theorem sub {s : Finset (Label X)} {a : Label X} (h : a ∈ s) :
    axis a ≤ coord X s := Finset.le_sup (f := axis) h

theorem all_in (i : ℤ) (x : X.X i) : ∃ s, x ∈ (coord X s).W i := by
  let M (i : ℤ) : Submodule k (X.X i) := {
    carrier := {y | ∃ s, y ∈ (coord X s).W i}
    zero_mem' := ⟨∅,zero_mem _⟩
    add_mem' := by
      rintro x y ⟨s,h⟩ ⟨t,g⟩
      exact ⟨s ⊔ t,add_mem ((coord X).monotone (show s ≤ s ⊔ t from le_sup_left) i h)
        ((coord X).monotone (show t ≤ s ⊔ t from le_sup_right) i g)⟩
    smul_mem' := by
      rintro c y ⟨s,h⟩
      exact ⟨s,Submodule.smul_mem _ c h⟩ }
  have m (a : Label X) : (vector a).2 ∈ M (vector a).1 :=
    ⟨{a},sub (Finset.mem_singleton_self _) _ (member a)⟩
  have u (j : ℤ) (w : U X j) : w.val ∈ M j := by
    suffices ⊤ ≤ (M j).comap (U X j).subtype from this (Submodule.mem_top (x := w))
    rw [← (bU X j).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact m ⟨j,.inr a⟩
  have h (w : H X i) : unitH X i w ∈ M i := by
    suffices ⊤ ≤ (M i).comap (unitH X i) from this (Submodule.mem_top (x := w))
    rw [← (bH X i).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact m ⟨i,.inl a⟩
  obtain ⟨⟨y,v,w⟩,rfl⟩ := surjective X i x
  obtain ⟨s,e⟩ := u (i-1) w
  have b : (X.d (i-1) i).hom w.val ∈ M i := ⟨s,(coord X s).closed _ _ _ e⟩
  exact show unitH X i y + (v.val + (X.d (i-1) i).hom w.val) ∈ M i from
    add_mem (h _) (add_mem (u _ _) b)

end GLCFoundations.FiniteSubcomplex.Envelope
