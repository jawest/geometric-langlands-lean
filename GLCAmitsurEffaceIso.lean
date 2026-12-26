import GLCAmitsurEffaceWord

/-! The canonical strict-to-word comparison for faithfully flat algebras.
All normalized semilinear rows are retained. No dual basis or retraction is
needed. -/
open CategoryTheory Simplicial
namespace GLCAmitsurEfface
open GLCAmitsurWord GLCAmitsurWord.Word
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}


variable [Module.FaithfullyFlat A B]

theorem word_injective (d : ℤ) : Function.Injective ((inclusion X Y B).f d) := by
  intro a b h
  apply Subtype.ext
  apply vertex_injective (B := B)
  have he := congrArg (fun x : productPart B X Y d => readRows x.val) h
  change readRows (extendRows (vertexL B a.val)) = readRows (extendRows (vertexL B b.val)) at he
  rwa [read_extend,read_extend] at he

theorem word_lifts (p : ∀ m, Module.Projective A (X.X m)) (N : ℕ)
    (bound : ∀ m, N < m → Limits.IsZero (X.X m)) : Lifts (inclusion X Y B) := by
  intro i x a e
  rw [show (productHom B X Y).d (i+1) (i+1+1) =
    ModuleCat.ofHom (productStep B X Y (i+1)) from CochainComplex.of_d _ _ _ _] at e
  change productPart B X Y (i+1) at x
  change strictPart X Y (i+1+1) at a
  have he := congrArg (fun t : productPart B X Y (i+1+1) => readRows t.val) e
  change readRows (extendRows (totalL (oddD (i+1)) (readRows x.val))) =
    readRows (extendRows (vertexL B a.val)) at he
  rw [read_extend,read_extend] at he
  obtain ⟨b,y,hb,hy,hx⟩ := relative p N bound (i+1) _ _ (read_ok x.property) _ he
  rw [next_odd,Bool.not_not] at hx
  rw [add_sub_cancel_right] at hy
  refine ⟨(⟨b,hb⟩ : strictPart X Y (i+1)),
    (⟨extendRows y,extend_ok hy.1 hy.2⟩ : productPart B X Y i),?_⟩
  rw [show (productHom B X Y).d i (i+1) =
    ModuleCat.ofHom (productStep B X Y i) from CochainComplex.of_d _ _ _ _]
  apply Subtype.ext
  change x.val = extendRows (vertexL B b) + extendRows (totalL (oddD i) (readRows (extendRows y)))
  rw [read_extend]
  have h := congrArg (fun z : Rows B X Y => extendL z) hx
  dsimp only at h
  rw [map_add] at h
  exact (extend_read (show Admissible (i+1) x.val from x.property).1).symm.trans h

/-- All cohomology degrees of the actual product total. The bound on the
source is the only finiteness needed for the induction. -/
theorem word_quasiIso (p : ∀ m, Module.Projective A (X.X m)) (N : ℕ)
    (bound : ∀ m, N < m → Limits.IsZero (X.X m)) :
    QuasiIso (inclusion X Y B) :=
  compare _ (word_lifts p N bound) word_injective

def word_iso (p : ∀ m, Module.Projective A (X.X m)) (N : ℕ)
    (bound : ∀ m, N < m → Limits.IsZero (X.X m)) (d : ℤ) :
    (strictHom X Y).homology d ≅ (productHom B X Y).homology d :=
  letI : QuasiIso (inclusion X Y B) := word_quasiIso p N bound
  asIso (HomologicalComplex.homologyMap (inclusion X Y B) d)

end
end GLCAmitsurEfface
