import GLCSweepTest
/-! # Additivity of integration on flags, from naturality on biproducts -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

namespace Linear
open EndpointPath
variable {k : Type u} [Field k] {A B : SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} k} {n : ℕ}
abbrev Fam (A : SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} k) (n : ℕ) := Family (underlying A) n

def sub (a b : Fam A n) : Fam A n where
  maps i := diff A (a.maps i) (b.maps i)
  prepend i j t w v := congrArg₂ (fun x y : A.obj t => x - y)
    (a.prepend i j t w v) (b.prepend i j t w v)

abbrev map (f : A ⟶ B) (a : Fam A n) : Fam B n :=
  (flagsMap (underlyingMap f)).app (op ⦋n⦌) a
abbrev integral (a : Fam A n) : A _⦋n⦌ :=
  (Integration.retract A).app (op ⦋n⦌) a

theorem natural (f : A ⟶ B) (a : Fam A n) :
    integral (map f a) = (f.app (op ⦋n⦌)).hom (integral a) :=
  congrFun (NatTrans.congr_app (Integration.retract_natural A f) (op ⦋n⦌)) a

theorem map_sub (f : A ⟶ B) (a b : Fam A n) :
    map f (sub a b) = sub (map f a) (map f b) := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext t w
  exact _root_.map_sub (f.app t).hom ((a.maps i).app t w) ((b.maps i).app t w)

variable (a b : Fam A n)
def pair : Fam (A ⊞ A) n := sub (map biprod.inl a) (map biprod.inr b)

theorem pair_map (f : A ⊞ A ⟶ A) :
    map f (pair a b) = sub (map (biprod.inl ≫ f) a) (map (biprod.inr ≫ f) b) := by
  rw [pair,map_sub]; rfl

theorem first : map biprod.fst (pair a b) = a := by
  rw [pair_map,biprod.inl_fst,biprod.inr_fst]
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext t w
  exact sub_zero (G := A.obj t) ((a.maps i).app t w)

theorem second : map (-biprod.snd) (pair a b) = b := by
  rw [pair_map,Preadditive.comp_neg,Preadditive.comp_neg,biprod.inl_snd,biprod.inr_snd,neg_zero]
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext t w
  let v : A.obj t := (b.maps i).app t w
  change (0 : A.obj t) - -v = v
  rw [zero_sub,neg_neg]

theorem both : map ((biprod.fst : A ⊞ A ⟶ A) - -biprod.snd) (pair a b) = sub a b := by
  rw [pair_map,sub_neg_eq_add,Preadditive.comp_add,Preadditive.comp_add,biprod.inl_fst,
    biprod.inr_fst,biprod.inl_snd,biprod.inr_snd,add_zero,zero_add]
  rfl

theorem integral_sub : integral (sub a b) = integral a - integral b := by
  have h := natural ((biprod.fst : A ⊞ A ⟶ A) - -biprod.snd) (pair a b)
  rw [both,NatTrans.app_sub,ModuleCat.hom_sub,LinearMap.sub_apply,
    ← natural,← natural,first,second] at h
  exact h

end Linear
end GLCFoundations.FieldStages.Weights.Sweep
