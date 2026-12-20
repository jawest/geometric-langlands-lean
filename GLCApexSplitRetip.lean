import GLCApexSplitInverse
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexSplit
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open FieldStages (model)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}
variable {J : Type u} [SmallCategory J] {g : shape J ⟶ ambient k}

open Spaces (Kan)
open Spaces.Straight (Hom)
open FilteredField.SpaceBridge (Out)

theorem witness {U V : Kan.{u}} (b : U ⟶ V) (f : V ⟶ U)
    (s : Hom (𝟙 U.val) (b ≫ f)) (t : Hom (𝟙 V.val) (f ≫ b)) :
    Cylinder.Witness Spaces.nerve (edge b) := by
  obtain ⟨H,h,g⟩ := s
  obtain ⟨L,l,r⟩ := t
  obtain ⟨x,u,w⟩ := Spaces.Subsets.hom_edge H (𝟙 U) (b ≫ f) h g
  obtain ⟨y,s,t⟩ := Spaces.Subsets.hom_edge L (𝟙 V) (f ≫ b) l r
  obtain ⟨a,c,d⟩ := withPath_faces b f x w _ u
  obtain ⟨i,j,m⟩ := withPath_faces f b y t _ s
  refine ⟨_,_,a,j,c.trans i.symm,d.trans ?_,m.trans ?_⟩
  · exact (ConeRotation.identity_edge _).trans (congrArg (Spaces.nerve.σ 0) (qedge b).src_eq.symm)
  exact (ConeRotation.identity_edge _).trans (congrArg (Spaces.nerve.σ 0) (qedge b).tgt_eq.symm)

variable [IsFiltered J] {w : ConeData g 0}

abbrev stageUnion (A : Ch k) (g : shape J ⟶ ambient k) : Kan.{u} :=
  ⟨union A g,unionKan A g⟩

/-- The inverse to the comparison can be used to change the apex in
any actual Kan cocone with the given tip, retaining its whole base. -/
theorem retip (a : PerfectNerve.Good A) (hw : IsColimitVertex g w)
    {E : K ⟶ Spaces.nerve.{u}} (z : ConeData E 0)
    (hz : z.tip = Right.point ((Spaces.fromSource A).obj (tip w))) :
    ∃ (b : (Spaces.fromSource A).obj (tip w) ⟶ stageUnion A g) (e : ConeData E 1),
      Hom (𝟙 _) (augment A hw ≫ b) ∧ Hom (𝟙 _) (b ≫ augment A hw) ∧
      (under E).δ 1 e = z ∧ e.tip = edge b ∧
      ((under E).δ 0 e).tip = Right.point (stageUnion A g) ∧
      (IsColimitVertex E z ↔ IsColimitVertex E ((under E).δ 0 e)) := by
  letI := Spaces.quasicategory.{u}
  obtain ⟨b,l,r⟩ := comparison a hw
  let u : (Spaces.fromSource A).obj (tip w) ⟶ stageUnion A g := b
  let f : stageUnion A g ⟶ (Spaces.fromSource A).obj (tip w) := augment A hw
  obtain ⟨e,s,t⟩ := Assembly.lift_edge (Assembly.target_lifts E) z (edge u)
    ((qedge u).src_eq.trans hz.symm)
  change e.tip = edge u at t
  refine ⟨u,e,l,r,s,t,(congrArg (Spaces.nerve.δ 0) t).trans (qedge u).tgt_eq,?_⟩
  have i := SpaceBridge.initial_iff (target E) (Assembly.target_lifts E) e
    (show Cylinder.Witness Spaces.nerve e.tip by rw [t];exact witness u f r l)
  rw [s] at i
  exact i

end GLCFoundations.ApexSplit
