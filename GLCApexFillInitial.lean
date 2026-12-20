import GLCApexFillCover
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


open Assembly
open ApexGlue (right_first constant_first)
theorem vertex {b y : ConeData d 0} (l : ConeData d 1)
    (s : (under d).δ 1 l = b) (t : (under d).δ 0 l = y) :
    ∃ j : Out b y _⦋0⦌, j.val = l := by
  refine ⟨⟨l,?_,?_⟩,rfl⟩
  · change (under d).map (Right.initial 0).op l = (under d).map (down 0).op b
    rw [Lifting.initial_face,show down 0 = 𝟙 _ from by
      ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,op_id,FunctorToTypes.map_id_apply]
    exact s
  change (under d).map (Right.tip 0).op l = y
  rw [show Right.tip 0 = SimplexCategory.δ 0 by ext i : 3;fin_cases i;rfl]
  exact t

theorem boundaries {b : ConeData d 0} (hb : IsColimitVertex d b) (y : ConeData d 0) :
    Covers (toUnit (Out b y)) := by
  constructor
  · intro z
    obtain ⟨l,s,t⟩ := Square.initial_edge hb y
    obtain ⟨j,_⟩ := vertex _ s t
    exact ⟨j,Subsingleton.elim (α:=PUnit.{u+2}) _ _⟩
  intro n w _ _
  have start (j : Fin (n+2)) : ApexNet.start ((lastShell w).face j.succ) = b := by
    change ApexNet.start (lastFaces w j.succ) = b
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,last_fixed]
      exact constant_first (S:=under d) b _
    | cast i =>
      change ApexNet.start (lastFaces w i.succ.castSucc) = b
      rw [last_old]
      exact right_first _
  obtain ⟨z,_,h⟩ := ApexNet.fill (anchored_of_initial hb) (lastShell w) start
  have old (j : Fin (n+2)) : (under d).δ j.castSucc z = (w.face j).val :=
    (h _).trans (last_old w j)
  refine ⟨⟨z,?_,?_⟩,?_,Subsingleton.elim (α:=PUnit.{u+2}) _ _⟩
  · erw [Lifting.initial_face]; exact (h _).trans (last_fixed w)
  · have j : Right.tip n ≫ SimplexCategory.δ (0 : Fin (n+2)).castSucc = Right.tip (n+1) := by
      rw [← Lifting.extend_face]; ext t : 3; exact Right.extend_tip _
    change (under d).map (Right.tip (n+1)).op z = y
    rw [← j,op_comp,FunctorToTypes.map_comp_apply]
    exact (congrArg ((under d).map (Right.tip n).op) (old 0)).trans (w.face 0).property.2
  intro j
  apply Subtype.ext
  rw [← Lifting.right_face]
  exact old j


theorem Rule.contracts (r : Rule X) : Reflection.contracts X := by
  let p := r.fill ⊥ (emptyMap (𝟙_ SSet) X)
  have z (f : X ⟶ X) : (⊥ : X.Subcomplex).ι ≫ f = emptyMap X X := by
    apply NatTrans.ext
    funext t x
    exact False.elim x.property
  obtain ⟨H,l,k,_⟩ := r.relative (emptyMap X X) (z (toUnit _ ≫ p)) (z (𝟙 X))
  exact ⟨p,H,NatTrans.ext (funext fun t => funext (l t)),NatTrans.ext (funext fun t => funext (k t))⟩

variable [SSet.Quasicategory K] [SSet.Quasicategory S]
  (h : Neighborhood.coneCondition K) (b : ConeData d 0)

include h in
theorem directed (c : Frequent (fun i : Window K => IsColimitVertex _ (seen i.val b)))
    (y : ConeData d 0) : Nonempty (Rule (WindowGlue.localMaps b y).sections) := by
  have e : Frequent (fun i : Window K => Full b y i.val) := by
    intro i
    obtain ⟨j,l,hj⟩ := c i
    exact ⟨j,l,⟨Rule.ofCovers (boundaries hj _)⟩⟩
  exact (finish (cover h e)).map (fun r => r.transport (WindowGlue.mapping b y h))

include h in
theorem initial (c : Frequent (fun i : Window K => IsColimitVertex _ (seen i.val b))) :
    IsColimitVertex d b :=
  (WindowGlue.initial_iff b h).mpr fun y => (directed h b c y).some.contracts


end GLCFoundations.ApexFill
