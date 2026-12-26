import GLCAmitsurWordDG
import GLCAmitsurLongLoop
import GLCMappingSimplicialComp

/-! Convert the intrinsic later-first convolution into the project's
earlier-first dg interface, preserving the Leibniz sign. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom

open GLCAmitsurWordDG GLCAmitsurWord GLCAmitsurRoof GLCAmitsurLong GLCAmitsurCup
open GLCAmitsurCohomologyRows

variable {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B]

def graded (X Y Z : Complex A) {p q n : ℤ} (h : p+q = n) :
    productPart B X Y p →ₗ[A] productPart B Y Z q →ₗ[A] productPart B X Z n where
  toFun f :=
    { toFun := fun g => regrade ((add_comm q p).trans h) (convolution B X Y Z q p g f)
      map_add' := fun x y => Subtype.ext (congrArg (fun v : productPart B X Z (q+p) => v.val)
        (map_add ((convolution B X Y Z q p).flip f) x y))
      map_smul' := fun c x => Subtype.ext (congrArg (fun v : productPart B X Z (q+p) => v.val)
        (map_smul ((convolution B X Y Z q p).flip f) c x)) }
  map_add' := fun x y => LinearMap.ext fun g => Subtype.ext
    (congrArg (fun v : productPart B X Z (q+p) => v.val) (map_add (convolution B X Y Z q p g) x y))
  map_smul' := fun c x => LinearMap.ext fun g => Subtype.ext
    (congrArg (fun v : productPart B X Z (q+p) => v.val) (map_smul (convolution B X Y Z q p g) c x))

theorem graded_val (X Y Z : Complex A) {p q n : ℤ} (h : p+q = n)
    (f : productPart B X Y p) (g : productPart B Y Z q) :
    (graded B X Y Z h f g).val = cup (oddD q) p g.val f.val := rfl

theorem sign (q : ℤ) {M : Type*} [AddCommGroup M] (x : M) :
    q.negOnePow • x = sg (oddD q) x := by
  by_cases h : q%2 = 1
  · have e : Odd q := ⟨q/2,by omega⟩
    simp [Int.negOnePow_odd _ e,oddD,h,sg,Units.smul_def]
  · have e : Even q := ⟨q/2,by omega⟩
    simp [Int.negOnePow_even _ e,oddD,h,sg,Units.smul_def]

theorem graded_d (X Y Z : Complex A) {p q n : ℤ} (h : p+q = n)
    (f : productPart B X Y p) (g : productPart B Y Z q) :
    delta B X Z n (graded B X Y Z h f g) =
      graded B X Y Z (show p+(q+1) = n+1 by omega) f (delta B Y Z q g) +
        q.negOnePow • graded B X Y Z (show p+1+q = n+1 by omega) (delta B X Y p f) g := by
  have hn : n = q+p := by omega
  subst hn
  rw [sign,delta_eq,delta_eq,delta_eq]
  apply Subtype.ext
  have z := convolution_d g f
  cases e : oddD q <;> rw [e] at z <;> exact z

/-- No connectivity assumption on the ℤ-complexes is required to use their
existing nonnegative portions, which are exactly what wordProduct uses. -/
def model (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    DgModel.{u,u,u+1} A (ZCh A) where
  hom E F := wordProduct E F B
  id E := identity B (portion E)
  comp := fun {E F G p q n} h => graded B (portion E) (portion F) (portion G) h
  id_closed E := (canonical A B).unit_d (portion E)
  id_comp := by
    intro E F p x
    exact Subtype.ext (right_id (X := portion E) (Y := portion F) (B := B) (q := p) x)
  comp_id := by
    intro E F p x
    exact Subtype.ext (left_id (X := portion E) (Y := portion F) (B := B) (q := p) x)
  assoc := by
    intro E F G H p q s pq qs pqs f g j e₁ e₂ e₃
    subst pq qs pqs
    apply Subtype.ext
    change cup (oddD s) (p+q) j.val (cup (oddD q) p g.val f.val) =
      cup (oddD (q+s)) p (cup (oddD s) q j.val g.val) f.val
    rw [add_comm p q,add_comm q s]
    exact GLCAmitsurWordDG.assoc (r := s) (p := q) j.val g.val (x := f.val) f.property
  leibniz := by
    intro E F G p q n f g h
    exact graded_d B (portion E) (portion F) (portion G) h f g

end GLCAmitsurIntrinsic
