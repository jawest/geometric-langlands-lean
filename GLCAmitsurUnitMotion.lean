import GLCAmitsurUnitPair
import GLCAmitsurUnitPulse

/-! Perturbing a unit homotopy by a prescribed normalized boundary
on moving edges. The perturbed homotopy still satisfies the exact
two unit laws and the relative condition. -/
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

open CategoryTheory.Abelian.DoldKan (N)
open GLCFoundations.AlexanderWhitney (chains)
open GLCAmitsurRoof GLCAmitsurLong GLCAmitsurProd GLCAmitsurDG
open GLCFoundations
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
variable {E F G : ZCh k} [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] [G.IsStrictlyGE 0]
variable (ε : B →ₗ[k] k) (hε : ε 1 = 1)

abbrev one : I.{u} (op ⦋1⦌) := SSet.stdSimplex.objMk (OrderHom.id)

open Classical in
def label (z : (N.obj (dg E F)).X 2)
    (w : (underlying (simplicialWord E F B) ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :
    (N.obj (dg E F)).X 2 :=
  if w.2.down.toOrderHom 0 ≠ w.2.down.toOrderHom 1 ∧
      (residual E F ε).app _ w.1 ≠ w.1 then z else 0

variable (z : (N.obj (dg E F)).X 2)
abbrev move := pulse (Y := dg E F) (S := underlying (simplicialWord E F B) ⊗ Δ[1]) (label ε z)

def onImage (E F : ZCh k) [F.IsStrictlyGE 0] (B : Type u) [CommRing B] [Algebra k B] :
    underlying (dg E F) ⊗ Δ[1] ⟶ underlying (simplicialWord E F B) ⊗ Δ[1] where
  app t p := ((embed E F B).app t p.1,p.2)
  naturality := by
    intro i j θ
    funext p
    exact Prod.ext (DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom ((embed E F B).naturality θ)) p.1) rfl

theorem move_end (t) (x : (simplicialWord E F B).obj t) (i : Fin 2) :
    atI (move ε z) t x (pt t i) = 0 := by
  refine zero_on (Y := dg E F) (label ε z) (endAt (underlying (simplicialWord E F B)) i) ?_ t x
  intro y
  apply if_neg
  exact fun h => h.1 rfl

include hε in
theorem move_fixed (t) (x : (dg E F).obj t) (s : I t) :
    atI (move ε z) t ((embed E F B).app t x) s = 0 := by
  refine zero_on (Y := dg E F) (label ε z) (onImage E F B) ?_ t (x,s)
  intro y
  apply if_neg
  intro h
  apply h.2
  change inject E F B (extract E F ε (inject E F B y.1)) = inject E F B y.1
  rw [extract_inject _ _ ε hε]

theorem move_one (x : (simplicialWord E F B) _⦋1⦌)
    (hx : (residual E F ε).app _ x ≠ x) :
    (AlexanderWhitney.project (dg E F) 1).hom (atI (move ε z) _ x one) =
      ((N.obj (dg E F)).d 2 1).hom z := by
  have e : label ε z (x,one) = z := if_pos ⟨by change (0 : Fin 2) ≠ 1; decide,hx⟩
  conv_rhs => rw [← e]
  have d (u : (underlying (simplicialWord E F B) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
      label ε z ((underlying (simplicialWord E F B) ⊗ Δ[1] : SSet.{u}).σ 0 u) = 0 :=
    if_neg (fun h => h.1 rfl)
  exact pulse_read (Y := dg E F) (S := underlying (simplicialWord E F B) ⊗ Δ[1]) (label ε z) d (x,one)

variable (H : PathOn (simplicialWord E F B))

def perturb : PathOn (simplicialWord E F B) where
  app t u :=
    value H t u.1 u.2 - (residual E F ε).app t (value H t u.1 u.2) +
      (residual E F ε).app t u.1 + (embed E F B).app t (atI (move ε z) t u.1 u.2)
  naturality := by
    intro i j θ
    funext u
    let W := simplicialWord E F B
    let q := residual E F ε
    let a := embed E F B
    let y := W.map θ u.1
    let s := (Δ[1] : SSet.{u}).map θ u.2
    have h : value H j y s = W.map θ (value H i u.1 u.2) := congrFun (H.naturality θ) u
    have l : atI (move ε z) j y s = (dg E F).map θ (atI (move ε z) i u.1 u.2) :=
      congrFun ((move ε z).naturality θ) u
    have b (x : W.obj i) : q.app j (W.map θ x) = W.map θ (q.app i x) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (q.naturality θ)) x
    have c (x : (dg E F).obj i) : a.app j ((dg E F).map θ x) = W.map θ (a.app i x) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (a.naturality θ)) x
    change value H j y s - q.app j (value H j y s) + q.app j (W.map θ u.1) +
      a.app j (atI (move ε z) j y s) = (W.map θ).hom
        (value H i u.1 u.2 - q.app i (value H i u.1 u.2) + q.app i u.1 +
          a.app i (atI (move ε z) i u.1 u.2))
    rw [h,l,b,b,c,map_add,map_add,map_sub]

theorem perturb_value (t) (x : (simplicialWord E F B).obj t) (s : I t) :
    value (perturb ε z H) t x s = value H t x s - (residual E F ε).app t (value H t x s) +
      (residual E F ε).app t x + (embed E F B).app t (atI (move ε z) t x s) := rfl

include hε in
theorem perturb_law (h : Law ε H) : Law ε (perturb ε z H) := by
  have a (t) (x : (dg E F).obj t) :
      (residual E F ε).app t ((embed E F B).app t x) = (embed E F B).app t x :=
    congrArg (fun v => (embed E F B).app t v)
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app (split E F ε hε) t)) x)
  refine ⟨?_,?_,?_⟩
  · intro t x
    rw [perturb_value,h.1,move_end,map_zero,add_zero,sub_add_cancel]
  · intro t x
    have b : (residual E F ε).app t ((residual E F ε).app t x) = (residual E F ε).app t x :=
      a t ((GLCAmitsurDG.project E F ε).app t x)
    rw [perturb_value,h.2.1,b,move_end,map_zero,add_zero,sub_self,zero_add]
  · intro t x s
    rw [perturb_value,h.2.2,move_fixed ε hε,map_zero,add_zero,sub_add_cancel]

include hε in
theorem perturb_extract (x : (simplicialWord E F B) _⦋1⦌) :
    extract E F ε (value (perturb ε z H) (op ⦋1⦌) x one) - extract E F ε x =
      atI (move ε z) (op ⦋1⦌) x one := by
  rw [perturb_value]
  have b (y : (simplicialWord E F B) _⦋1⦌) :
      extract E F ε ((residual E F ε).app (op ⦋1⦌) y) = extract E F ε y :=
    extract_inject E F ε hε _
  unfold extract at *
  rw [map_add,map_add,map_sub,b,b,sub_self,zero_add]
  change _ + extract E F ε (inject E F B _) - _ = _
  rw [extract_inject _ _ ε hε,add_sub_cancel_left]

end GLCAmitsurUnit
