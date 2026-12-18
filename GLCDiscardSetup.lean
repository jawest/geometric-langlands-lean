import GLCDirectTest
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
variable {k : Type u} [Field k]
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {J : Type u}

variable (D : Finset J ⥤ Ch k) (B : Ch k)

def transition {s t : Finset J} (_ : s ⟶ t) : B ⟶ B :=
  if s = t then 𝟙 _ else 0

/-- Every proper inclusion kills the second summand. -/
def stages : Finset J ⥤ Ch k where
  obj s := D.obj s ⊞ B
  map f := biprod.map (D.map f) (transition B f)
  map_id s := by apply biprod.hom_ext <;> simp [transition]
  map_comp := by
    intro s t r f g
    have a := leOfHom f
    have b := leOfHom g
    have h : transition B (f ≫ g) = transition B f ≫ transition B g := by
      unfold transition
      by_cases h : s = r
      · subst r
        simp [le_antisymm a b]
      by_cases l : s = t
      · subst t; simp [h]
      simp [h,l]
    apply biprod.hom_ext <;> simp [h]

def projection : stages D B ⟶ D where
  app _ := biprod.fst
  naturality _ _ _ := biprod.map_fst _ _

def sectionMap : D ⟶ stages D B where
  app _ := biprod.inl
  naturality _ _ _ := (biprod.inl_map _ _).symm

def contraction (H : Homotopy (𝟙 B) 0) (s : Finset J) :
    Homotopy (𝟙 ((stages D B).obj s)) ((projection D B).app s ≫ (sectionMap D B).app s) := by
  let X := D.obj s
  simpa only [comp_id,comp_zero,zero_comp,add_zero,biprod.total] using
    (Homotopy.refl ((biprod.fst : X ⊞ B ⟶ X) ≫ biprod.inl)).add
      ((H.compLeft (biprod.snd : X ⊞ B ⟶ B)).compRight (biprod.inr : B ⟶ X ⊞ B))

def comparison (H : Homotopy (𝟙 B) 0) (s : Finset J) :
    HomotopyEquiv ((stages D B).obj s) (D.obj s) :=
  ⟨(projection D B).app s,(sectionMap D B).app s,(contraction D B H s).symm,
    Homotopy.ofEq biprod.inl_fst⟩

theorem quasi (H : Homotopy (𝟙 B) 0) (s : Finset J) :
    QuasiIso ((projection D B).app s) :=
  inferInstanceAs (QuasiIso (comparison D B H s).hom)

theorem killed {s t : Finset J} (h : s < t) :
    (biprod.inr : B ⟶ (stages D B).obj s) ≫ (stages D B).map (homOfLE h.le) = 0 := by
  simp [stages,transition,h.ne]

theorem nonmonic (hb : ¬ IsZero B) {s t : Finset J} (h : s < t) :
    ¬ Mono ((stages D B).map (homOfLE h.le)) := by
  intro hh
  have a : (biprod.inr : B ⟶ (stages D B).obj s) = 0 :=
    (cancel_mono ((stages D B).map (homOfLE h.le))).mp ((killed D B h).trans (zero_comp.symm))
  apply hb
  apply (IsZero.iff_id_eq_zero B).mpr
  rw [← biprod.inr_snd (X := D.obj s) (Y := B),a,zero_comp]

end GLCFoundations.FieldStages.Weights.Discard
