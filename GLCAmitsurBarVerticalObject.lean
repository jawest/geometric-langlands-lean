import GLCAmitsurBarVertical

/-! Natural maps of complexes for the extra slot, including the vertex of
the split cover. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarVertical
open GLCAmitsurBarPrism GLCAmitsurBarObstruction GLCAmitsurBarClass
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k l : SimplexCategory}


variable {X Y : Complex A}
local notation "U" => tensorActions B X
local notation "V" => tensorActions B Y
local notation "D" => diagramOf B X
local notation "E" => diagramOf B Y
variable (e : B →ₐ[A] A) (x : Family (A := A) (diagramOf B X) (diagramOf B Y))


def unitAt (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) (i : SimplexCategory) :
    X ⟶ (diagramOf B X).obj i where
  f := gen B X i
  comm' := by
    intro m n _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def dropAt (e : B →ₐ[A] A) (Y : Complex A) (i : SimplexCategory) :
    (diagramOf B Y).obj (T i) ⟶ (diagramOf B Y).obj i where
  f n := lower e Y n i
  comm' := by
    intro m n _
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b y
    rfl

theorem drop_head (i : SimplexCategory) (r : Pow A B ⦋0⦌) :
    drop e i (changeOf A B (head i) r) = algebraMap A (Pow A B i) (ev e r) := by
  have h : (drop e i).comp (changeOf A B (head i)) = (Algebra.ofId A _).comp (ev e) := by
    apply slot_ext
    intro p b
    have hp : p = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
    subst p
    rw [AlgHom.comp_apply, AlgHom.comp_apply, changeOf, mapSlots_slot]
    change drop e i (slot A B ((T i).len+1) 0 b) = algebraMap A (Pow A B i) (e b * 1)
    rw [mul_one, drop_zero]
  exact DFunLike.congr_fun h r

theorem lower_head (Y : Complex A) (i : SimplexCategory) (n : ℕ) :
    op B Y n (head i) ≫ lower e Y n i = (leave Y e).f n ≫ gen B Y i n := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r y
  change drop e i (changeOf A B (head i) r) ⊗ₜ[A] y =
    (1 : Pow A B i) ⊗ₜ[A] (ev e r • y)
  rw [drop_head, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

theorem gen_base (B : Type u) [CommRing B] [Algebra A B] (f : X ⟶ Y)
    (i : SimplexCategory) (m : ℕ) :
    gen B X i m ≫ ((fromBase B f).app i).f m = f.f m ≫ gen B Y i m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

def evaluate (e : B →ₐ[A] A) : X ⟶ Y := enter B X ≫ x.app ⦋0⦌ ≫ leave Y e

theorem d_object (i : SimplexCategory) (m : ℕ) :
    gen B X i m ≫ vertical true (objPart x e i) m m =
      gen B X i m ≫ (diagonal (x.app i) - diagonal ((fromBase B (evaluate x e)).app i)) m m := by
  have h : pre (unitAt B X i) (objPart x e i) =
      post (dropAt e Y i)
        (pre (unitAt B X ⦋0⦌) (x.squares.path (head i)).hom -
         pre (unitAt B X i) (x.squares.path (tail i)).hom) := by
    funext p q
    exact prolong_gen (𝟙 i) _
  have w := congrArg (vertical true) h
  rw [vert_pre, vert_post, map_sub, vert_pre, vert_pre, track_vertical, track_vertical] at w
  have z := congrFun (congrFun w m) m
  change gen B X i m ≫ vertical true (objPart x e i) m m = _ at z
  rw [z]
  simp only [pre, post, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, diagonal_apply,
    HomologicalComplex.comp_f, unitAt, dropAt, Preadditive.comp_sub,
    Preadditive.sub_comp, gen_base, evaluate]
  simp only [← Category.assoc, gen_op]
  simp only [Category.assoc]
  change _ = _ - (enter B X).f m ≫ (x.app ⦋0⦌).f m ≫ (leave Y e).f m ≫ gen B Y i m
  have l := lower_head e Y i m
  have r := lower_tail e Y m i
  unfold op at l r
  rw [l, r, Category.comp_id]
  change _ = _ - gen B X ⦋0⦌ m ≫ (x.app ⦋0⦌).f m ≫ (leave Y e).f m ≫ gen B Y i m
  abel

end
end GLCAmitsurBarVertical
