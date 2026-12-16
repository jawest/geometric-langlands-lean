import GLCStableFan

/-! # Finite families in the field-complex nerve

The same vertex represents both discrete cones. We use all mixed
intervals in the right mapping spaces, including higher simplices.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open scoped ZeroObject
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.StableSquare
open CoherentNerve CoherentNerve.Right CoherentNerve.Span.Under CoherentNerve.Reflection
open SimplicialModule
open ConeTrack (rightMaps rightIso rightRestrict)

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (T : CochainComplex A ℤ)
  {J : Type} [Fintype J] (F : J → CochainComplex A ℤ) [HasBiproduct F]
  {t : SimplexCategoryᵒᵖ}

namespace Product
open SignedCospan

def gather (x : ∀ j, (M k T (F j)).obj t) : (M k T (⨁ F)).obj t :=
  ∑ j, res k T (biproduct.ι F j) t (x j)

theorem project (x : ∀ j, (M k T (F j)).obj t) (i : J) :
    res k T (biproduct.π F i) t (gather k T F x) = x i := by
  rw [gather,map_sum,Finset.sum_eq_single i]
  · rw [← res_comp,biproduct.ι_π_self,res_id]
  · intro j _ h
    rw [← res_comp,biproduct.ι_π_ne _ (h),res_zero]
  simp

theorem recover (x : (M k T (⨁ F)).obj t) :
    gather k T F (fun j => res k T (biproduct.π F j) t x) = x := by
  let e : ((⨁ F) ⟶ (⨁ F)) →+ (M k T (⨁ F)).obj t :=
    { toFun := fun f => res k T f t x
      map_zero' := res_zero k T t x
      map_add' := fun a b => res_add k T a b t x }
  unfold gather
  simp_rw [← res_comp]
  change ∑ j, e (biproduct.π F j ≫ biproduct.ι F j) = x
  rw [← map_sum,biproduct.total]
  exact res_id k T t x

theorem split : Splits (fun j => underlyingMap (FiberCone.push k T (biproduct.π F j))) := by
  intro r
  constructor
  · intro x y h
    exact (recover k T F (t := r) x).symm.trans
      ((congrArg (gather k T F (t := r)) h).trans (recover k T F y))
  intro z
  exact ⟨gather k T F (t := r) z,funext (project k T F z)⟩

theorem right : Splits (fun j => FiberCone.rightPush k T (biproduct.π F j)) :=
  (split k T F).onModel.transport (rightIso k (⨁ F) T)
    (fun j => rightIso k (F j) T)

/-- The product comparison on the actual right mapping spaces is a product
in simplicial sets, witnessed by the projections of the chain biproduct. -/
def limit : IsLimit (Fan.mk (rightMaps k (⨁ F) T)
    (fun j => FiberCone.rightPush k T (biproduct.π F j))) :=
  (right k T F).limit

end Product

namespace Coproduct
open SignedSpan

def gather (x : ∀ j, (M k T (F j)).obj t) : (M k T (⨁ F)).obj t :=
  ∑ j, res k T (biproduct.π F j) t (x j)

theorem project (x : ∀ j, (M k T (F j)).obj t) (i : J) :
    res k T (biproduct.ι F i) t (gather k T F x) = x i := by
  rw [gather,map_sum,Finset.sum_eq_single i]
  · rw [← res_comp,biproduct.ι_π_self,res_id]
  · intro j _ h
    rw [← res_comp,biproduct.ι_π_ne _ (Ne.symm h),res_zero]
  simp

theorem recover (x : (M k T (⨁ F)).obj t) :
    gather k T F (fun j => res k T (biproduct.ι F j) t x) = x := by
  let e : ((⨁ F) ⟶ (⨁ F)) →+ (M k T (⨁ F)).obj t :=
    { toFun := fun f => res k T f t x
      map_zero' := res_zero k T t x
      map_add' := fun a b => res_add k T a b t x }
  unfold gather
  simp_rw [← res_comp]
  change ∑ j, e (biproduct.π F j ≫ biproduct.ι F j) = x
  rw [← map_sum,biproduct.total]
  exact res_id k T t x

theorem split : Splits (fun j => underlyingMap (MappingFiber.restrict k T (biproduct.ι F j))) := by
  intro r
  constructor
  · intro x y h
    exact (recover k T F (t := r) x).symm.trans
      ((congrArg (gather k T F (t := r)) h).trans (recover k T F y))
  intro z
  exact ⟨gather k T F (t := r) z,funext (project k T F z)⟩

theorem right : Splits (fun j => rightRestrict k T (biproduct.ι F j)) :=
  (split k T F).onModel.transport (rightIso k T (⨁ F))
    (fun j => rightIso k T (F j))

/-- The coproduct comparison on the actual right mapping spaces is a product
in simplicial sets, witnessed by the inclusions of the chain biproduct. -/
def limit : IsLimit (Fan.mk (rightMaps k T (⨁ F))
    (fun j => rightRestrict k T (biproduct.ι F j))) :=
  (right k T F).limit

end Coproduct

end GLCFoundations.StableSquare
