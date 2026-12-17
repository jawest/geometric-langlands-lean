import GLCReedySplit
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject

open CategoryTheory.Abelian.DoldKan (N Γ)
open MonoidalCategory PathExtension
open Cocones.Assembly
variable {k : Type u} [Field k] {X Y Z : SimplicialObject (Mod k)} {n : ℕ}
local instance eqv : (N (A := Mod k)).IsEquivalence :=
  inferInstanceAs (Abelian.DoldKan.equivalence (A := Mod k)).functor.IsEquivalence
local instance add : Preadditive (SimplicialObject (Mod k)) :=
  inferInstanceAs (Preadditive (SimplexCategoryᵒᵖ ⥤ Mod k))

theorem exact_kernel (e : X ⟶ X) (p : e ≫ e = e)
    (h : ∀ n, effect n e = 𝟙 _) : (N.obj (kernel e)).Acyclic := by
  let r := kernel.lift e (𝟙 X - e) (by rw [Preadditive.sub_comp,id_comp,p,sub_self])
  have eq : kernel.ι e ≫ r = 𝟙 _ := by
    apply (cancel_mono (kernel.ι e)).mp
    rw [assoc,kernel.lift_ι,Preadditive.comp_sub,comp_id,kernel.condition,sub_zero,id_comp]
  intro n
  have z : effect n (kernel.ι e) = 0 := by
    rw [← comp_id (effect n (kernel.ι e)),← h n,effect_comp,kernel.condition,effect,
      Functor.map_zero,homologyMap_zero]
  rw [exactAt_iff_isZero_homology,IsZero.iff_id_eq_zero]
  have a : effect n (𝟙 (kernel e)) = 𝟙 _ := by rw [effect,N.map_id,homologyMap_id]
  rw [← a,← eq,← effect_comp,z,zero_comp]

/-- A cartesian simplicial homotopy fixed on the zero section. -/
def Deforms (e : X ⟶ X) : Prop :=
  ∃ H : underlying X ⊗ Δ[1] ⟶ underlying X,
    endpoint _ 0 ≫ H = 𝟙 _ ∧ endpoint _ 1 ≫ H = underlyingMap e ∧
    zeroLine X ≫ H = zeroOn X Δ[1]

abbrev atTime (H : underlying X ⊗ Δ[1] ⟶ underlying Y)
    (t : SimplexCategoryᵒᵖ) (x : X.obj t) (i : (Δ[1] : SSet.{u}).obj t) : Y.obj t :=
  H.app t (x,i)

def adjust (e : X ⟶ X) (j : Y ⟶ X) (H : underlying X ⊗ Δ[1] ⟶ underlying Y) :
    underlying X ⊗ Δ[1] ⟶ underlying X where
  app t z := (e.app t).hom z.1 + (j.app t).hom
    (atTime H t z.1 z.2 - atTime H t 0 z.2)
  naturality t s θ := by
    funext z
    let time := (Δ[1] : SSet.{u}).map θ z.2
    have h (x : X.obj t) : atTime H s ((X.map θ).hom x) time =
        (Y.map θ).hom (atTime H t x z.2) := congrFun (H.naturality θ) (x,z.2)
    have l := h 0
    rw [map_zero] at l
    change (e.app s).hom ((X.map θ).hom z.1) + (j.app s).hom
      (atTime H s ((X.map θ).hom z.1) time - atTime H s 0 time) =
      (X.map θ).hom (_ + (j.app t).hom _)
    rw [l,h,← map_sub,map_add]
    exact congrArg₂ (· + ·) (congrArg (fun g => ModuleCat.Hom.hom g z.1) (e.naturality θ))
      (congrArg (fun g => ModuleCat.Hom.hom g (atTime H t z.1 z.2 - atTime H t 0 z.2))
        (j.naturality θ))

theorem deform (e : X ⟶ X) (p : e ≫ e = e) (h : ∀ n, effect n e = 𝟙 _) :
    Deforms e := by
  let r := kernel.lift e (𝟙 X - e) (by rw [Preadditive.sub_comp,id_comp,p,sub_self])
  obtain ⟨H,a,b⟩ := connect (exact_kernel e p h) (underlyingMap r) (zeroOn _ _)
  refine ⟨adjust e (kernel.ι e) H,?_,?_,?_⟩
  · apply NatTrans.ext
    funext t x
    have v (y : X.obj t) : atTime H t y (SSet.stdSimplex.const 1 0 t) = (r.app t).hom y :=
      congrFun (NatTrans.congr_app a t) y
    have l : r ≫ kernel.ι e = 𝟙 X - e := kernel.lift_ι _ _ _
    change (e.app t).hom x + ((kernel.ι e).app t).hom
      (atTime H t x (SSet.stdSimplex.const 1 0 t) - atTime H t 0 (SSet.stdSimplex.const 1 0 t)) = x
    rw [v,v,map_zero,sub_zero,← LinearMap.comp_apply,← ModuleCat.hom_comp,← NatTrans.comp_app,
      l,NatTrans.app_sub,ModuleCat.hom_sub,LinearMap.sub_apply,add_sub_cancel]
    rfl
  · apply NatTrans.ext
    funext t x
    have v (y : X.obj t) : atTime H t y (SSet.stdSimplex.const 1 1 t) = (0 : (kernel e).obj t) :=
      congrFun (NatTrans.congr_app b t) y
    change (e.app t).hom x + ((kernel.ι e).app t).hom
      (atTime H t x (SSet.stdSimplex.const 1 1 t) - atTime H t 0 (SSet.stdSimplex.const 1 1 t)) = _
    rw [v,v,sub_self,map_zero,add_zero]
    rfl
  apply NatTrans.ext
  funext t x
  change (e.app t).hom 0 + ((kernel.ι e).app t).hom
      (atTime H t 0 x - atTime H t 0 x) = 0
  rw [map_zero,sub_self,map_zero,add_zero]

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
