import GLCStableZero

/-! # Products on right mapping spaces via compatible path families

A degreewise product comparison lifts to the actual right slice. The
argument works for arbitrary small index sets, including the empty set.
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

variable {J : Type} {K : SSet.{u}} {L : J → SSet.{u}}

def Splits (p : ∀ j, K ⟶ L j) : Prop :=
  ∀ t : SimplexCategoryᵒᵖ, Function.Bijective (fun x : K.obj t => fun j => (p j).app t x)

variable {p : ∀ j, K ⟶ L j}

theorem Splits.ext (h : Splits p) {t : SimplexCategoryᵒᵖ} {x y : K.obj t}
    (e : ∀ j, (p j).app t x = (p j).app t y) : x = y := (h t).1 (funext e)

def Splits.lift (h : Splits p) {S : SSet.{u}} (a : ∀ j, S ⟶ L j) : S ⟶ K where
  app t x := ((h t).2 (fun j => (a j).app t x)).choose
  naturality s t θ := by
    funext x
    apply h.ext
    intro j
    refine Eq.trans ?_ (FunctorToTypes.naturality _ _ (p j) θ _).symm
    exact (congrFun (((h t).2 (fun j => (a j).app t (S.map θ x))).choose_spec) j).trans
      ((FunctorToTypes.naturality _ _ (a j) θ x).trans
        (congrArg ((L j).map θ) (congrFun (((h s).2 (fun j => (a j).app s x)).choose_spec) j).symm))

theorem Splits.fac (h : Splits p) {S : SSet.{u}} (a : ∀ j, S ⟶ L j) (j : J) :
    h.lift a ≫ p j = a j := by
  apply NatTrans.ext
  funext t x
  exact congrFun (((h t).2 (fun j => (a j).app t x)).choose_spec) j

def Splits.limit (h : Splits p) : IsLimit (Fan.mk K p) :=
  mkFanLimit _ (fun s => h.lift s.proj) (fun s j => h.fac s.proj j) (by
    intro s m e
    apply NatTrans.ext
    funext t x
    apply h.ext
    intro j
    exact congrFun (NatTrans.congr_app ((e j).trans (h.fac s.proj j).symm) t) x)

variable {n : ℕ}

def Splits.merge (h : Splits p) (a : ∀ j, Family (L j) n) : Family K n where
  maps i := h.lift (fun j => (a j).maps i)
  prepend i l t b c := by
    apply h.ext
    intro j
    exact (congrFun (NatTrans.congr_app (h.fac (fun j => (a j).maps i) j) t) (Right.join b c)).trans
      (((a j).prepend i l t b c).trans
        (congrFun (NatTrans.congr_app (h.fac (fun j => (a j).maps l) j) t) c).symm)

theorem Splits.onModel (h : Splits p) : Splits (fun j => model.{u,v}.map (p j)) := by
  intro t
  constructor
  · intro x y e
    apply ULift.ext
    apply Family.ext
    funext i
    apply NatTrans.ext
    funext s a
    apply h.ext
    intro j
    exact congrArg (fun z : ULift.{v} (Family (L j) t.unop.len) =>
      (z.down.maps i).app s a) (congrFun e j)
  intro z
  refine ⟨ULift.up (h.merge (n := t.unop.len) (fun j => (z j).down)),?_⟩
  funext j
  apply ULift.ext
  apply Family.ext
  funext i
  exact h.fac (fun j => (z j).down.maps i) j

theorem Splits.transport (h : Splits p) {R : SSet.{u}} {U : J → SSet.{u}}
    (e : R ≅ K) (d : ∀ j, U j ≅ L j) :
    Splits (fun j => e.hom ≫ p j ≫ (d j).inv) := by
  intro t
  constructor
  · intro x y a
    apply (e.app t).toEquiv.injective
    apply h.ext
    intro j
    exact ((d j).app t).toEquiv.symm.injective (congrFun a j)
  intro z
  obtain ⟨x,hx⟩ := (h t).2 (fun j => (d j).hom.app t (z j))
  refine ⟨e.inv.app t x,?_⟩
  funext j
  change (d j).inv.app t ((p j).app t (e.hom.app t (e.inv.app t x))) = _
  rw [show e.hom.app t (e.inv.app t x) = x from congrFun (NatTrans.congr_app e.inv_hom_id t) x]
  exact (congrArg ((d j).inv.app t) (congrFun hx j)).trans
    (congrFun (NatTrans.congr_app (d j).hom_inv_id t) (z j))

end GLCFoundations.StableSquare
