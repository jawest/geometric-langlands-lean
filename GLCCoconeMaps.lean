import GLCCoconeInitial

/-! # Gluing right mapping spaces of two specified cocones

Right mapping spaces preserve a strict pullback at prescribed endpoints.
In particular a simplex attachment gives this pullback for every pair
of cocones. No fibrancy or contractibility of that pullback is inferred.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open Right (space)
open Reflection (onRight)

namespace Maps
variable {P B : SSet.{u}} {i : P ⟶ K} {j : P ⟶ L} {a : K ⟶ B} {b : L ⟶ B}
  (sq : IsPullback i j a b)

include sq in
theorem ext {x y : P _⦋n⦌} (h : i.app _ x = i.app _ y) (k : j.app _ x = j.app _ y) : x = y := by
  apply SSet.yonedaEquiv.symm.injective
  apply sq.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · exact h
  exact k

include sq in
theorem assemble (x : K _⦋n⦌) (y : L _⦋n⦌) (e : a.app _ x = b.app _ y) :
    ∃ z : P _⦋n⦌, i.app _ z = x ∧ j.app _ z = y := by
  have w : SSet.yonedaEquiv.symm x ≫ a = SSet.yonedaEquiv.symm y ≫ b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,e]
  refine ⟨SSet.yonedaEquiv (sq.lift _ _ w),?_,?_⟩
  · rw [← SSet.yonedaEquiv_comp,sq.lift_fst,Equiv.apply_symm_apply]
  rw [← SSet.yonedaEquiv_comp,sq.lift_snd,Equiv.apply_symm_apply]

def act (i : P ⟶ K) (x y : P _⦋0⦌) : space x y ⟶ space (i.app _ x) (i.app _ y) :=
  onRight i rfl rfl

variable (x y : P _⦋0⦌)
include sq in
theorem agree (x : P _⦋0⦌) : b.app _ (j.app _ x) = a.app _ (i.app _ x) :=
  congrFun (NatTrans.congr_app sq.w.symm _) x

def other := onRight b (agree sq x) (agree sq y)

variable (c : PullbackCone (act a (i.app _ x) (i.app _ y)) (other sq x y))

theorem join (t : SimplexCategoryᵒᵖ) (z : c.pt.obj t) :
    ∃ w : (space x y).obj t,
      (act i x y).app t w = c.fst.app t z ∧ (act j x y).app t w = c.snd.app t z := by
  let l := c.fst.app t z
  let r := c.snd.app t z
  have h : a.app _ l.val = b.app _ r.val := congrArg Subtype.val
    (congrFun (NatTrans.congr_app c.condition t) z)
  obtain ⟨w,u,v⟩ := assemble sq (n := t.unop.len+1) l.val r.val h
  refine ⟨⟨w,?_,?_⟩,Subtype.ext u,Subtype.ext v⟩
  · apply ext sq (n := t.unop.len)
    · rw [FunctorToTypes.naturality,FunctorToTypes.naturality,u,l.property.1]
    rw [FunctorToTypes.naturality,FunctorToTypes.naturality,v,r.property.1]
  apply ext sq (n := 0)
  · rw [FunctorToTypes.naturality,u,l.property.2]
  rw [FunctorToTypes.naturality,v,r.property.2]

include sq in
theorem unique {t : SimplexCategoryᵒᵖ} {u v : (space x y).obj t}
    (h : (act i x y).app t u = (act i x y).app t v)
    (k : (act j x y).app t u = (act j x y).app t v) : u = v := by
  apply Subtype.ext
  exact ext sq (n := t.unop.len+1) (congrArg Subtype.val h) (congrArg Subtype.val k)

def lift : c.pt ⟶ space x y where
  app t z := (join sq x y c t z).choose
  naturality t r θ := by
    funext z
    apply unique sq x y
    · exact (join sq x y c r _).choose_spec.1.trans
        ((FunctorToTypes.naturality _ _ c.fst θ z).trans
          ((congrArg ((space (i.app _ x) (i.app _ y)).map θ) (join sq x y c t z).choose_spec.1.symm).trans
            (FunctorToTypes.naturality _ _ (act i x y) θ _).symm))
    exact (join sq x y c r _).choose_spec.2.trans
      ((FunctorToTypes.naturality _ _ c.snd θ z).trans
        ((congrArg ((space (j.app _ x) (j.app _ y)).map θ) (join sq x y c t z).choose_spec.2.symm).trans
          (FunctorToTypes.naturality _ _ (act j x y) θ _).symm))

theorem pullback :
    IsPullback (act i x y) (act j x y) (act a (i.app _ x) (i.app _ y)) (other sq x y) := by
  have e : act i x y ≫ act a (i.app _ x) (i.app _ y) = act j x y ≫ other sq x y := by
    apply NatTrans.ext
    funext t z
    exact Subtype.ext (congrFun (NatTrans.congr_app sq.w _) z.val)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk e (lift sq x y) ?_ ?_ ?_)
  · intro c; apply NatTrans.ext; funext t z; exact (join sq x y c t z).choose_spec.1
  · intro c; apply NatTrans.ext; funext t z; exact (join sq x y c t z).choose_spec.2
  intro c m l r
  apply NatTrans.ext
  funext t z
  exact unique sq x y ((congrFun (NatTrans.congr_app l t) z).trans
    (join sq x y c t z).choose_spec.1.symm) ((congrFun (NatTrans.congr_app r t) z).trans
    (join sq x y c t z).choose_spec.2.symm)

end Maps

open Maps (act other)

theorem attach_maps {P : SSet.{u}} (d : P ⟶ S) {f : (∂Δ[m] : SSet.{u}) ⟶ K}
    {i : K ⟶ P} {s : Δ[m] ⟶ P} (h : IsPushout f (∂Δ[m]).ι i s)
    (x y : (under d) _⦋0⦌) :
    let l := restrict i (d := d) rfl
    IsPullback (act l x y) (act (restrict s rfl) x y)
      (act (restrict f rfl) (l.app _ x) (l.app _ y)) (other (attach d m h) x y) :=
  Maps.pullback (attach d m h) x y

end GLCFoundations.CoherentNerve.Cocones
