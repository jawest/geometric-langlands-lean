import GLCAmitsurDGMap

/-! A prescribed retraction, with a cylinder stationary on its entire
section. Applied to the actual word and linear dg mapping objects. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof GLCFoundations
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurDG
variable {A : Type u} [CommRing A]
variable {L M T U : ZCh A}

open GLCDKFree Simplicial MonoidalCategory
open GLCFoundations.SimplicialModule (underlying)
open CategoryTheory.Abelian.DoldKan (N)

attribute [local instance] HasDerivedCategory.standard
variable {X Y : SM A}

def relative (e : X ⟶ X) (H : underlying X ⊗ Δ[1] ⟶ underlying X) :
    underlying X ⊗ Δ[1] ⟶ underlying X where
  app t z := value H t z.1 z.2 - value H t (e.app t z.1) z.2 + e.app t z.1
  naturality := by
    intro i j θ
    funext z
    have a (x : X.obj i) :
        value H j (X.map θ x) ((Δ[1] : SSet.{u}).map θ z.2) = X.map θ (value H i x z.2) :=
      congrFun (H.naturality θ) (x,z.2)
    have b : e.app j (X.map θ z.1) = X.map θ (e.app i z.1) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.naturality θ)) z.1
    change value H j (X.map θ z.1) ((Δ[1] : SSet.{u}).map θ z.2) -
      value H j (e.app j (X.map θ z.1)) ((Δ[1] : SSet.{u}).map θ z.2) +
      e.app j (X.map θ z.1) =
      (X.map θ).hom (value H i z.1 z.2 - value H i (e.app i z.1) z.2 + e.app i z.1)
    rw [map_add,map_sub,b,a,a]

def Strong (i : X ⟶ Y) (p : Y ⟶ X) : Prop :=
  i ≫ p = 𝟙 _ ∧ ∃ H : underlying Y ⊗ Δ[1] ⟶ underlying Y,
    endAt _ 0 ≫ H = 𝟙 _ ∧ endAt _ 1 ≫ H = forgetMap (p ≫ i) ∧
      ∀ t (x : X.obj t) s, value H t (i.app t x) s = i.app t x

theorem strong_of_split (i : X ⟶ Y) (p : Y ⟶ X) (r : i ≫ p = 𝟙 X)
    (h : QuasiIso (N.map i)) : Strong i p := by
  have e : forgetMap i ≫ forgetMap p = 𝟙 _ :=
    (show forgetMap i ≫ forgetMap p = forgetMap (i ≫ p) from rfl).trans
      ((congrArg forgetMap r).trans rfl)
  obtain ⟨v,_,w⟩ := GLCDKFree.inverse i h
  have z := congrArg (fun a => a ≫ DerivedCategory.Q.map (push p)) w
  dsimp only at z
  rw [← image_right,← image_right,Category.assoc,e,Category.comp_id,Category.id_comp] at z
  have c : GLCDKFree.image (forgetMap (p ≫ i)) = GLCDKFree.image (𝟙 (underlying Y)) := by
    change GLCDKFree.image (forgetMap p ≫ forgetMap i) = _
    rw [image_right,← z,← image_right,w]
  obtain ⟨H,h₀,h₁⟩ := GLCDKFree.realize c
  let q := p ≫ i
  have fix (t) (x : X.obj t) : q.app t (i.app t x) = i.app t x := by
    have a : i ≫ q = i := by rw [show q = p ≫ i from rfl,← Category.assoc,r,Category.id_comp]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app a t)) x
  refine ⟨r,relative q H,?_,?_,?_⟩
  · apply NatTrans.ext
    funext t y
    have a (x : Y.obj t) : value H t x (SSet.stdSimplex.const 1 0 t) = x :=
      congrFun (NatTrans.congr_app h₀ t) x
    change value H t y (SSet.stdSimplex.const 1 0 t) -
      value H t (q.app t y) (SSet.stdSimplex.const 1 0 t) + q.app t y = y
    rw [a,a,sub_add_cancel]
  · apply NatTrans.ext
    funext t y
    have a (x : Y.obj t) : value H t x (SSet.stdSimplex.const 1 1 t) = q.app t x :=
      congrFun (NatTrans.congr_app h₁ t) x
    have b : q.app t (q.app t y) = q.app t y := fix t (p.app t y)
    change value H t y (SSet.stdSimplex.const 1 1 t) -
      value H t (q.app t y) (SSet.stdSimplex.const 1 1 t) + q.app t y = q.app t y
    rw [a,a,b,sub_self,zero_add]
  · intro t x s
    change value H t (i.app t x) s - value H t (q.app t (i.app t x)) s +
      q.app t (i.app t x) = i.app t x
    rw [fix,sub_self,zero_add]

variable {B : Type u} [CommRing B] [Algebra A B] (L T) [L.IsStrictlyGE 0] [T.IsStrictlyGE 0]
    (ε : B →ₗ[A] A) (hε : ε 1 = 1)

include hε in
theorem deformation : Strong (embed L T B) (project L T ε) :=
  strong_of_split _ _ (split L T ε hε) (embedded L T ε hε)

theorem projection_map (n : ℕ) :
    homologyMap (N.map (project L T ε)) n = (dgH L T ε hε n).inv := by
  rw [← cancel_epi (dgH L T ε hε n).hom,Iso.hom_inv_id,← dgH_map,
    ← homologyMap_comp,← N.map_comp,split _ _ ε hε,N.map_id,homologyMap_id]

open DerivedCategory GLCAmitsurAll
variable {S : ZCh A} (a : ℤ) [L.IsStrictlyLE a] (p : ∀ i, Projective (L.X i))
  (s : L ⟶ S) [QuasiIso s]

def ordinary (n : ℕ) :
    (N.obj (dg L T)).homology n ≃+ (Q.obj S ⟶ (Q.obj T)⟦-(n:ℤ)⟧) :=
  (dgH L T ε hε n).toLinearEquiv.toAddEquiv.trans
    (resolved ε hε (of_connective T (n+1)) a p s)

theorem commutes (n : ℕ) (x : (GLCAmitsurLong.normalized L T B).homology n) :
    ordinary L T ε hε a p s n (homologyMap (N.map (project L T ε)) n x) =
      resolved ε hε (of_connective T (n+1)) a p s x := by
  rw [projection_map L T ε hε]
  change resolved ε hε (of_connective T (n+1)) a p s
    ((dgH L T ε hε n).hom ((dgH L T ε hε n).inv x)) = _
  exact congrArg _ (GLCAmitsurLong.cancel_inv _ _)

theorem roof (n : ℕ) (f : L ⟶ T⟦-(n:ℤ)⟧) :
    ordinary L T ε hε a p s n (homologyMap (N.map (project L T ε)) n
      (ofShift ε hε (of_connective T n) f)) =
      inv (Q.map s) ≫ Q.map f ≫ ((Q.commShiftIso (-(n:ℤ))).app T).hom := by
  rw [commutes]
  exact resolved_apply ε hε (of_connective T (n+1)) a p s f

end GLCAmitsurDG
