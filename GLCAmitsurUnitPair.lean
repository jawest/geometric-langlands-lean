import GLCAmitsurUnitTile

/-! The actual right-unit whiskering on the later arrow and left-unit
whiskering on the earlier one. The boundary is relative to the dg image. -/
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

open scoped TensorProduct
open GLCFoundations.AlexanderWhitney (pointwise)

section
variable {R : Type u} [CommRing R] {X Y Z : SM R}

abbrev PathOn (X : SM R) := underlying X ⊗ Δ[1] ⟶ underlying X

def pair (H : PathOn X) (K : PathOn Y) :
    (underlying X ⊗ underlying Y) ⊗ Δ[1] ⟶ underlying X ⊗ underlying Y where
  app t z := (value H t z.1.1 z.2,value K t z.1.2 z.2)
  naturality := by
    intro i j θ
    funext z
    exact Prod.ext (congrFun (H.naturality θ) (z.1.1,z.2)) (congrFun (K.naturality θ) (z.1.2,z.2))

def binary (m : pointwise X Y ⟶ Z) : underlying X ⊗ underlying Y ⟶ underlying Z where
  app t z := (m.app t).hom (z.1 ⊗ₜ[R] z.2)
  naturality := by
    intro i j θ
    funext z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (m.naturality θ)) (z.1 ⊗ₜ[R] z.2)

def still (X : SM R) : PathOn X := GLCDKFree.fst _
end

open GLCAmitsurRoof GLCAmitsurLong GLCAmitsurProd GLCAmitsurDG
open GLCFoundations
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
variable {E F G : ZCh k} [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] [G.IsStrictlyGE 0]
variable (ε : B →ₗ[k] k) (hε : ε 1 = 1)

def Law (H : PathOn (simplicialWord E F B)) : Prop :=
  (∀ t x, value H t x (pt t 0) = x) ∧
  (∀ t x, value H t x (pt t 1) = (residual E F ε).app t x) ∧
  (∀ t (x : (dg E F).obj t) s, value H t ((embed E F B).app t x) s = (embed E F B).app t x)

include hε in
theorem prescribed (E F : ZCh k) [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] :
    ∃ H : PathOn (simplicialWord E F B), Law ε H := by
  obtain ⟨H,a,b,_,c⟩ := units E F ε hε
  rw [left _ _ ε hε] at b
  exact ⟨H,fun t x => congrFun (NatTrans.congr_app a t) x,
    fun t x => congrFun (NatTrans.congr_app b t) x,c⟩

include hε in
theorem endpoints {H : PathOn (simplicialWord E F B)} (h : Law ε H) :
    endAt _ 0 ≫ H = 𝟙 _ ∧ endAt _ 1 ≫ H = forgetMap (leftAction E F ε) ∧
      endAt _ 1 ≫ H = forgetMap (rightAction E F ε) := by
  rw [left _ _ ε hε,right _ _ ε hε]
  have a : endAt _ 1 ≫ H = forgetMap (residual E F ε) :=
    NatTrans.ext (funext fun t => funext fun x => h.2.1 t x)
  exact ⟨NatTrans.ext (funext fun t => funext fun x => h.1 t x),a,a⟩

abbrev times (E F G : ZCh k) [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] [G.IsStrictlyGE 0] :=
  binary (compose E F G ε)

variable (H : PathOn (simplicialWord F G B)) (K : PathOn (simplicialWord E F B))
abbrev tile := triangle (pair H K) (pair H (still _) ≫ times ε E F G)
  (pair (still _) K ≫ times ε E F G)

include hε in
theorem faces (h : Law ε H) (l : Law ε K) (t)
    (g : (simplicialWord F G B).obj t) (f : (simplicialWord E F B).obj t) (s : I t) :
    eval (tile ε H K) t (g,f) ((side 2).app t s) = (times ε E F G).app t (value H t g s,f) ∧
    eval (tile ε H K) t (g,f) ((side 1).app t s) = (times ε E F G).app t (g,value K t f s) ∧
    eval (tile ε H K) t (g,f) ((side 0).app t s) = (times ε E F G).app t (g,f) := by
  refine boundary (pair H K) (pair H (still _) ≫ times ε E F G)
    (pair (still _) K ≫ times ε E F G) (times ε E F G) ?_ ?_ ?_ t (g,f) s
  · exact fun i z => Prod.ext (h.1 i z.1) (l.1 i z.2)
  · intro i z a
    let n := i.unop.len
    let x : (simplicialWord F G B) _⦋n⦌ := z.1
    let y : (simplicialWord E F B) _⦋n⦌ := z.2
    change mul E F G ε (n := n) (value H i x (pt i a)) y = mul E F G ε x y ∧
      mul E F G ε x (value K i y (pt i a)) = mul E F G ε x y
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rw [h.1,l.1]
      exact ⟨rfl,rfl⟩
    · rw [h.2.1,l.2.1]
      change mul E F G ε (inject F G B (extract F G ε x)) y = _ ∧
        mul E F G ε x (inject E F B (extract E F ε y)) = _
      simp only [formula,extract_inject _ _ ε hε,and_self]
  · intro i z a
    let x := value H i z.1 (pt i 1)
    let y := value K i z.2 (pt i 1)
    change (times ε E F G).app i (value H i x a,y) = (times ε E F G).app i (x,value K i y a)
    have r : value H i x a = x := by
      unfold x
      rw [h.2.1]
      exact h.2.2 i ((GLCAmitsurDG.project F G ε).app i z.1) a
    have u : value K i y a = y := by
      unfold y
      rw [l.2.1]
      exact l.2.2 i ((GLCAmitsurDG.project E F ε).app i z.2) a
    rw [r,u]

theorem stationary (h : Law ε H) (l : Law ε K) (t)
    (y : (dg F G).obj t) (x : (dg E F).obj t) (z : J t) :
    let p := ((embed F G B).app t y,(embed E F B).app t x)
    eval (tile ε H K) t p z = (times ε E F G).app t p := by
  intro p
  have a (s : I t) : (pair H K).app t (p,s) = p :=
    Prod.ext (h.2.2 t y s) (l.2.2 t x s)
  have b (s : I t) : (pair H (still _)).app t (p,s) = p :=
    Prod.ext (h.2.2 t y s) rfl
  have c (s : I t) : (pair (still _) K).app t (p,s) = p :=
    Prod.ext rfl (l.2.2 t x s)
  have d (s : I t) : atI (pair H (still _) ≫ times ε E F G) t p s = (times ε E F G).app t p :=
    congrArg ((times ε E F G).app t) (b s)
  have e (s : I t) : atI (pair (still _) K ≫ times ε E F G) t p s = (times ε E F G).app t p :=
    congrArg ((times ε E F G).app t) (c s)
  simp only [tile,eval,triangle,gap,a,d,e,sub_self,add_zero]

end GLCAmitsurUnit
