import GLCAmitsurProdLaw

/-! Fill a triangle of two loops on a contracting parameter space.
Coordinates a and b respectively collapse 12 and 01. -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open GLCFoundations.SimplicialModule (underlying)
open GLCDKFree (SM value endAt forgetMap)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 200000
namespace GLCAmitsurUnit

abbrev I (t : SimplexCategoryᵒᵖ) := (Δ[1] : SSet.{u}).obj t
abbrev J (t : SimplexCategoryᵒᵖ) := (Δ[2] : SSet.{u}).obj t
abbrev side (k : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  SSet.stdSimplex.map (SimplexCategory.δ k)
abbrev cut (k : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.σ k)
abbrev pt (t : SimplexCategoryᵒᵖ) (j : Fin 2) : I.{u} t := SSet.stdSimplex.const 1 j t

theorem cuts (t : SimplexCategoryᵒᵖ) (s : I.{u} t) :
    ((cut 1).app t ((side 2).app t s) = s ∧
     (cut 0).app t ((side 2).app t s) = pt t 0) ∧
    ((cut 1).app t ((side 1).app t s) = s ∧
     (cut 0).app t ((side 1).app t s) = s) ∧
    ((cut 1).app t ((side 0).app t s) = pt t 1 ∧
     (cut 0).app t ((side 0).app t s) = s) := by
  have h (i : Fin 3) (j : Fin 2) (g : ⦋1⦌ ⟶ ⦋1⦌) (e : SimplexCategory.δ i ≫ SimplexCategory.σ j = g) :
      (cut j).app t ((side i).app t s) = (SSet.stdSimplex.map g).app t s := by
    rw [← e,CategoryTheory.Functor.map_comp]
    rfl
  have hs : (SSet.stdSimplex.map (𝟙 ⦋1⦌)).app t s = s := by
    rw [CategoryTheory.Functor.map_id]; rfl
  refine ⟨⟨(h 2 1 (𝟙 _) ?_).trans hs,h 2 0 (SimplexCategory.const _ _ 0) ?_⟩,
    ⟨(h 1 1 (𝟙 _) ?_).trans hs,(h 1 0 (𝟙 _) ?_).trans hs⟩,
    ⟨h 0 1 (SimplexCategory.const _ _ 1) ?_,(h 0 0 (𝟙 _) ?_).trans hs⟩⟩ <;>
    ext i <;> fin_cases i <;> rfl

variable {k : Type u} [CommRing k] {S : SSet.{u}} {Y : SM k}
abbrev atI (r : S ⊗ Δ[1] ⟶ underlying Y) (t : SimplexCategoryᵒᵖ)
    (x : S.obj t) (s : I t) : Y.obj t := r.app t (x,s)

variable (C : S ⊗ Δ[1] ⟶ S) (R L : S ⊗ Δ[1] ⟶ underlying Y)
def gap (t : SimplexCategoryᵒᵖ) (x : S.obj t) (a b : I t) : Y.obj t :=
  atI R t (C.app t (x,b)) a - atI L t (C.app t (x,b)) a

def triangle : S ⊗ Δ[2] ⟶ underlying Y where
  app t z :=
    let a := (cut 1).app t z.2
    let b := (cut 0).app t z.2
    atI L t z.1 a + (gap C R L t z.1 a b - gap C R L t z.1 b a)
  naturality := by
    intro i j θ
    funext z
    have e (r : S ⊗ Δ[1] ⟶ underlying Y) (x : S.obj i) (s : I i) :
        atI r j (S.map θ x) ((Δ[1] : SSet.{u}).map θ s) = Y.map θ (atI r i x s) :=
      congrFun (r.naturality θ) (x,s)
    have f (x : S.obj i) (s : I i) :
        C.app j (S.map θ x, (Δ[1] : SSet.{u}).map θ s) = S.map θ (C.app i (x,s)) :=
      congrFun (C.naturality θ) (x,s)
    let a := (cut 1).app i z.2
    let b := (cut 0).app i z.2
    let h := (Δ[1] : SSet.{u}).map θ
    change atI L j (S.map θ z.1) (h a) + (gap C R L j (S.map θ z.1) (h a) (h b) -
      gap C R L j (S.map θ z.1) (h b) (h a)) =
      (Y.map θ).hom (atI L i z.1 a + (gap C R L i z.1 a b - gap C R L i z.1 b a))
    simp only [h,gap,f,e,map_add,map_sub]

abbrev eval (D : S ⊗ Δ[2] ⟶ underlying Y) (t : SimplexCategoryᵒᵖ)
    (x : S.obj t) (s : J t) : Y.obj t := D.app t (x,s)

theorem boundary (m : S ⟶ underlying Y)
    (start : ∀ t x, C.app t (x,pt t 0) = x)
    (loops : ∀ t x i, atI R t x (pt t i) = m.app t x ∧ atI L t x (pt t i) = m.app t x)
    (agree : ∀ t x s, atI R t (C.app t (x,pt t 1)) s = atI L t (C.app t (x,pt t 1)) s)
    (t) (x : S.obj t) (s : I t) :
    eval (triangle C R L) t x ((side 2).app t s) = atI R t x s ∧
    eval (triangle C R L) t x ((side 1).app t s) = atI L t x s ∧
    eval (triangle C R L) t x ((side 0).app t s) = m.app t x := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := cuts t s
  have z (i : Fin 2) : gap C R L t x (pt t i) s = 0 := by
    rw [gap,(loops _ _ _).1,(loops _ _ _).2,sub_self]
  have w : gap C R L t x s (pt t 1) = 0 := sub_eq_zero.mpr (agree _ _ _)
  dsimp only [eval,triangle]
  rw [a,b,c,d,e,f,z,z,w,sub_zero,sub_self,sub_self,add_zero,add_zero,
    (loops _ _ _).2,gap,start]
  simp

end GLCAmitsurUnit
