import GLCApexFillRule
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.ApexFill
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open SpaceBridge (Out)
open Overlap (Chart seen cut)
open Matching (shrink)
open Neighborhood (Window)
open EndpointPath (I hold)
open PathExtension (endpoint)
open CoherentNerve.Span (clock)
open ChosenFiniteProducts (toUnit)
variable {K S P X Y : SSet.{u+1}} {d : K ⟶ S} {b y : ConeData d 0}
  {A : P.Subcomplex} {U V W : K.Subcomplex}

abbrev localOut (b y : ConeData d 0) (U : K.Subcomplex) := Out (seen U b) (seen U y)

structure State (b y : ConeData d 0) where
  dom : K.Subcomplex
  rule : Rule (localOut b y dom)

def Extends (a c : State b y) :=
  ∃ h : a.dom ≤ c.dom, Rule.Along c.rule (shrink b y h) a.rule

instance order : Preorder (State b y) where
  le := Extends
  le_refl a := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans a c f i j := by
    obtain ⟨p,l⟩ := i
    obtain ⟨q,m⟩ := j
    refine ⟨p.trans q,fun A z => ?_⟩
    exact (congrArg (fun v => v ≫ shrink b y p) (m A z)).trans (l A (z ≫ shrink b y q))

theorem dom_le {a c : State b y} (e : a ≤ c) : a.dom ≤ c.dom := e.choose

def emptyMap (P X : SSet.{u+1}) : ((⊥ : P.Subcomplex) : SSet) ⟶ X where
  app _ z := False.elim z.property
  naturality _ _ _ := funext fun z => False.elim z.property

def raw (g : P ⟶ localOut b y U) (a : P ⟶ Right.space b.tip y.tip)
    (e : ∀ t x, (g.app t x).val.tip = (a.app t x).val) :
    Chart (emptyMap P (Out b y)) a where
  dom := U
  val := g
  tipEq := e
  rel := by apply NatTrans.ext; funext _ z; exact False.elim z.property

theorem eq_of_cover {C : Set (State b y)} (non : C.Nonempty)
    (h : ∀ v ∈ C, v.dom ≤ U) (cov : ∀ t (z : K.obj t), z ∈ U.obj t → ∃ v ∈ C, z ∈ v.dom.obj t)
    {f g : P ⟶ localOut b y U}
    (eq : ∀ v (p : v ∈ C), f ≫ shrink b y (h v p) = g ≫ shrink b y (h v p)) : f = g := by
  apply NatTrans.ext
  funext t x
  apply Subtype.ext
  obtain ⟨u,p⟩ := non
  apply ConeData.ext
  · exact (congrArg (fun a : (localOut b y u.dom).obj t => a.val.tip)
      (congrFun (NatTrans.congr_app (eq u p) t) x))
  apply NatTrans.ext
  funext s z
  obtain ⟨v,l,m⟩ := cov s z.val z.property
  exact congrArg (fun a : (localOut b y v.dom).obj t => a.val.cells.app s ⟨z.val,m⟩)
    (congrFun (NatTrans.congr_app (eq v l) t) x)

variable {C : Set (State b y)} (c : C.Nonempty) (ch : IsChain (· ≤ ·) C)
    (h : ∀ v ∈ C, v.dom ≤ U) (cov : ∀ t (z : K.obj t), z ∈ U.obj t → ∃ v ∈ C, z ∈ v.dom.obj t)
    (m : (A : SSet) ⟶ localOut b y U)

def answer (v : C) := v.val.rule.fill A (m ≫ shrink b y (h _ v.property))

theorem agree {v w : C} (p : v.val ≤ w.val) :
    answer h m w ≫ shrink b y (dom_le p) = answer h m v :=
  p.choose_spec A (m ≫ shrink b y (h _ w.property))

include c ch cov in
theorem combine :
    ∃ f : P ⟶ localOut b y U, A.ι ≫ f = m ∧ ∀ v : C, f ≫ shrink b y (h _ v.property) = answer h m v := by
  let a : C := ⟨_,c.choose_spec⟩
  let α : P ⟶ Right.space b.tip y.tip :=
    answer h m a ≫ Maps.act (target _) (seen a.val.dom b) (seen a.val.dom y)
  have common (v w : C) : ∃ x : C, v.val ≤ x.val ∧ w.val ≤ x.val := by
    obtain ⟨o,e,p,q⟩ := ch.directedOn _ v.property _ w.property
    exact ⟨⟨o,e⟩,p,q⟩
  have atTip (v w : C) (e : v.val ≤ w.val) t x :
      ((answer h m v).app t x).val.tip = ((answer h m w).app t x).val.tip :=
    congrArg (fun z : (localOut b y v.val.dom).obj t => z.val.tip)
      (congrFun (NatTrans.congr_app (agree h m (v:=v) (w:=w) e).symm t) x)
  let u (v : C) : Chart (emptyMap P (Out b y)) α := raw (answer h m v) α (by
    intro t x
    obtain ⟨o,p,q⟩ := common v a
    exact (atTip _ _ p t x).trans (atTip _ _ q t x).symm)
  have le (v w : C) (e : v.val ≤ w.val) : u v ≤ u w := by
    refine ⟨dom_le e,fun t x s z i _ => ?_⟩
    exact congrArg (fun l : (localOut b y v.val.dom).obj t => l.val.cells.app s ⟨z,i⟩)
      (congrFun (NatTrans.congr_app (agree h m (v:=v) (w:=w) e).symm t) x)
  have cover : ∀ t (z : K.obj t), z ∈ U.obj t → ∃ v ∈ Set.range u, z ∈ v.dom.obj t := by
    intro t z i
    obtain ⟨v,j,k⟩ := cov t z i
    exact ⟨_,Set.mem_range_self (f:=u) ⟨v,j⟩,k⟩
  have ok : ∀ v ∈ Set.range u, ∀ w ∈ Set.range u, v.Agree w := by
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    obtain ⟨o,p,q⟩ := common v w
    exact Viable.common (le _ _ p) (le _ _ q)
  let f := Chart.combine cover ok
  have eq (v : C) : f ≫ shrink b y (h _ v.property) = answer h m v := by
    apply NatTrans.ext
    funext t x
    apply Subtype.ext
    apply ConeData.ext ((u v).tipEq t x).symm
    apply NatTrans.ext
    funext s z
    exact Chart.cell_eq cover ok t x s ⟨z.val,h _ v.property _ z.property⟩
      (u v) (Set.mem_range_self _) z.property
  refine ⟨f,eq_of_cover c h cov ?_,eq⟩
  intro v p
  rw [assoc,eq ⟨v,p⟩]
  exact v.rule.fixed _ _

end GLCFoundations.ApexFill
