import GLCAmitsurOrdinaryMap

/-! Whisker a specified edge through either tensor slot, with a cylinder
on every simplex fixing zero for every time parameter. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open GLCAmitsurIntrinsic GLCAmitsurEnriched GLCAmitsurRoof
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurInvert
variable {A : Type u} [CommRing A]
open GLCAmitsurOrdinary CochainComplex.HomComplex

open GLCDKFree
open GLCFoundations.SimplicialModule (underlying)
section
variable {X Y Z : SimplicialObject (ModuleCat.{u} A)}
variable (p : pointwise X Y ⟶ Z)

def act (y : Y _⦋0⦌) : underlying X ⟶ underlying Z where
  app t x := (p.app t).hom (x ⊗ₜ[A] (Y.map (⦋t.unop.len⦌.const ⦋0⦌ 0).op).hom y)
  naturality := by
    intro i j θ
    funext x
    have e := ConcreteCategory.congr_hom (p.naturality θ)
      ((show X.obj i from x) ⊗ₜ[A] (Y.map (i.unop.const ⦋0⦌ 0).op).hom y)
    change (p.app j).hom ((X.map θ).hom x ⊗ₜ[A]
      (Y.map θ).hom ((Y.map (i.unop.const ⦋0⦌ 0).op).hom y)) = _ at e
    rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← CategoryTheory.Functor.map_comp,
      show (i.unop.const ⦋0⦌ 0).op ≫ θ = (j.unop.const ⦋0⦌ 0).op from
        congrArg Quiver.Hom.op (Subsingleton.elim (θ.unop ≫ i.unop.const ⦋0⦌ 0) _)] at e
    exact e

def sweep (t : Y _⦋1⦌) : underlying X ⊗ Δ[1] ⟶ underlying Z where
  app i w := (p.app i).hom (w.1 ⊗ₜ[A] (Y.map w.2.down.op).hom t)
  naturality := by
    intro i j θ
    funext w
    have e := ConcreteCategory.congr_hom (p.naturality θ)
      ((show X.obj i from w.1) ⊗ₜ[A] (Y.map w.2.down.op).hom t)
    change (p.app j).hom ((X.map θ).hom w.1 ⊗ₜ[A]
      (Y.map θ).hom ((Y.map w.2.down.op).hom t)) = _ at e
    rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← CategoryTheory.Functor.map_comp] at e
    exact e

theorem sweep_end (t : Y _⦋1⦌) (r s : Fin 2) (h : r ≠ s) :
    endAt (underlying X) r ≫ sweep p t = act p ((Y.δ s).hom t) := by
  apply NatTrans.ext
  funext i x
  change (p.app i).hom ((show X.obj i from x) ⊗ₜ[A] (Y.map (i.unop.const ⦋1⦌ r).op).hom t) =
    (p.app i).hom ((show X.obj i from x) ⊗ₜ[A]
      (Y.map (i.unop.const ⦋0⦌ 0).op).hom ((Y.map (SimplexCategory.δ s).op).hom t))
  have e : i.unop.const ⦋0⦌ 0 ≫ SimplexCategory.δ s = i.unop.const ⦋1⦌ r := by
    fin_cases r <;> fin_cases s <;> first | exact (h rfl).elim | (ext a; rfl)
  rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← CategoryTheory.Functor.map_comp,← op_comp,e]

theorem moves (q : pointwise X Y ⟶ X) (t : Y _⦋1⦌)
    (h : act q ((Y.δ 1).hom t) = 𝟙 _) : deforms (act q ((Y.δ 0).hom t)) := by
  refine ⟨sweep q t,(sweep_end q t 0 1 (by decide)).trans h,
    sweep_end q t 1 0 (by decide),?_⟩
  intro i a
  change (q.app i).hom ((0 : X.obj i) ⊗ₜ[A] _) = 0
  rw [TensorProduct.zero_tmul,map_zero]

end
section
variable {I : Type v} (C : DgModel.{u,u,v} A I) (i j k l : I)

abbrev pre (x : V C i j) := act (compose C i j k) x
abbrev post (y : V C j k) := act (flipPair (compose C i j k)) y

theorem pre_id : pre C i i j (identitySimplex C i 0) = 𝟙 _ := by
  apply NatTrans.ext
  funext t x
  refine (congrArg (multiply C i i j (n := t.unop.len) x)
    ((GLCAmitsurIntrinsic.identitySimplex_map C i (⦋t.unop.len⦌.const ⦋0⦌ 0)).trans
      (GLCAmitsurIntrinsic.simpId_one C i t.unop.len).symm)).trans ?_
  have h := congrArg (fun m => (pointwiseRight (space C i j)).inv ≫ m) (compose_rightId C i j)
  dsimp only at h
  rw [Iso.inv_hom_id] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h t) x

theorem post_id : post C i j j (identitySimplex C j 0) = 𝟙 _ := by
  apply NatTrans.ext
  funext t x
  refine (congrArg (fun y => multiply C i j j (n := t.unop.len) y x)
    ((GLCAmitsurIntrinsic.identitySimplex_map C j (⦋t.unop.len⦌.const ⦋0⦌ 0)).trans
      (GLCAmitsurIntrinsic.simpId_one C j t.unop.len).symm)).trans ?_
  have h := congrArg (fun m => (pointwiseLeft (space C i j)).inv ≫ m) (compose_leftId C i j)
  dsimp only at h
  rw [Iso.inv_hom_id] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h t) x

theorem constant_mul (x : V C i j) (y : V C j k) (n : ℕ) :
    ((space C i k).map (⦋n⦌.const ⦋0⦌ 0).op).hom (multiply C i j k y x) =
    multiply C i j k (((space C j k).map (⦋n⦌.const ⦋0⦌ 0).op).hom y)
      (((space C i j).map (⦋n⦌.const ⦋0⦌ 0).op).hom x) :=
  (ConcreteCategory.congr_hom ((compose C i j k).naturality
    (⦋n⦌.const ⦋0⦌ 0).op) (y ⊗ₜ[A] x)).symm

theorem pre_comp (x : V C i j) (y : V C j k) :
    pre C j k l y ≫ pre C i j l x = pre C i k l (multiply C i j k y x) := by
  apply NatTrans.ext
  funext t z
  let a := (⦋t.unop.len⦌.const ⦋0⦌ 0).op
  refine Eq.trans ?_ (congrArg (multiply C i k l (n := t.unop.len) z)
    (constant_mul C i j k x y t.unop.len)).symm
  exact eval_assoc _ _ _ _ (compose_assoc C i j k l) (n := t.unop.len) z
    (((space C j k).map a).hom y) (((space C i j).map a).hom x)

theorem post_comp (x : V C j k) (y : V C k l) :
    post C i j k x ≫ post C i k l y = post C i j l (multiply C j k l y x) := by
  apply NatTrans.ext
  funext t z
  let a := (⦋t.unop.len⦌.const ⦋0⦌ 0).op
  refine Eq.trans ?_ (congrArg (fun w => multiply C i j l (n := t.unop.len) w z)
    (constant_mul C j k l x y t.unop.len)).symm
  exact (eval_assoc _ _ _ _ (compose_assoc C i j k l) (n := t.unop.len)
    (((space C k l).map a).hom y) (((space C j k).map a).hom x) z).symm

theorem pre_moves (x : V C i j) (y : V C j i) (t : (space C i i) _⦋1⦌)
    (a : ((space C i i).δ 1).hom t = identitySimplex C i 0)
    (b : ((space C i i).δ 0).hom t = multiply C i j i y x) :
    deforms (pre C j i k y ≫ pre C i j k x) := by
  rw [pre_comp,← b]
  exact moves _ t (by rw [a]; exact pre_id C i k)

theorem post_moves (x : V C i j) (y : V C j i) (t : (space C i i) _⦋1⦌)
    (a : ((space C i i).δ 1).hom t = identitySimplex C i 0)
    (b : ((space C i i).δ 0).hom t = multiply C i j i y x) :
    deforms (post C k i j x ≫ post C k j i y) := by
  rw [post_comp,← b]
  exact moves _ t (by rw [a]; exact post_id C k i)

end

end GLCAmitsurInvert
