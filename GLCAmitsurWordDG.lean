import GLCAmitsurWordUnit

/-! A project-local dg category on the canonical diagrams, with
Hom complexes fixed to productHom. The degree casts in the laws
retain all entries definitionally. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWordDG
open GLCAmitsurWord GLCAmitsurCup GLCAmitsurBarCycles
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}



def regrade {p q : ℤ} (e : p = q) (x : productPart B X Y p) : productPart B X Y q :=
  ⟨x.val, by subst q; exact x.property⟩

/-- Differential on the actual word Hom complex. -/
def delta (B : Type u) [CommRing B] [Algebra A B] (X Y : Complex A) (p : ℤ) :
    productPart B X Y p →ₗ[A] productPart B X Y (p+1) :=
  ((productHom B X Y).d p (p+1)).hom

theorem delta_eq (B : Type u) [CommRing B] [Algebra A B] (X Y : Complex A) (p : ℤ) :
    delta B X Y p = productStep B X Y p := by
  rw [delta,product_d]
  rfl

theorem delta_sq {q : ℤ} (x : productPart B X Y q) :
    delta B X Y (q+1) (delta B X Y q x) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((productHom B X Y).d_comp_d q (q+1) (q+1+1))) x

/-- Composition, identities and laws for the prescribed cochain complexes.
The later map occupies the first factor of the bilinear pairing. -/
structure DG (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] where
  mul : ∀ (X Y Z : Complex A) (p q : ℤ),
    productPart B Y Z p →ₗ[A] productPart B X Y q →ₗ[A] productPart B X Z (p+q)
  unit : ∀ X : Complex A, productPart B X X 0
  unit_d : ∀ X, delta B X X 0 (unit X) = 0
  left : ∀ {X Y : Complex A} {q : ℤ} (x : productPart B X Y q),
    regrade (zero_add q) (mul X Y Y 0 q (unit Y) x) = x
  right : ∀ {X Y : Complex A} {q : ℤ} (x : productPart B X Y q),
    regrade (add_zero q) (mul X X Y q 0 x (unit X)) = x
  associative : ∀ {X Y Z U : Complex A} {r p q : ℤ}
    (z : productPart B Z U r) (y : productPart B Y Z p) (x : productPart B X Y q),
    mul X Z U r (p+q) z (mul X Y Z p q y x) =
      regrade (add_assoc r p q) (mul X Y U (r+p) q (mul Y Z U r p z y) x)
  leibniz : ∀ {X Y Z : Complex A} {p q : ℤ}
    (y : productPart B Y Z p) (x : productPart B X Y q),
    delta B X Z (p+q) (mul X Y Z p q y x) =
      regrade (show p+1+q = p+q+1 by omega) (mul X Y Z (p+1) q (delta B Y Z p y) x) +
      sg (oddD p) (regrade (add_assoc p q 1).symm (mul X Y Z p (q+1) y (delta B X Y q x)))

def canonical (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : DG A B where
  mul := convolution B
  unit := identity B
  unit_d := by intro X; rw [delta_eq]; exact closed B X
  left := fun x => Subtype.ext (left_id x)
  right := fun x => Subtype.ext (right_id x)
  associative := fun z y x => Subtype.ext (convolution_assoc z y x)
  leibniz := by
    intro X Y Z p q y x
    rw [delta_eq,delta_eq,delta_eq]
    apply Subtype.ext
    have h := convolution_d y x
    cases e : oddD p <;> rw [e] at h <;> exact h

end
end GLCAmitsurWordDG
