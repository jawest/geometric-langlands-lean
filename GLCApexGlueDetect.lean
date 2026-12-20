import GLCApexGlueLeg
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexGlue
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}

variable [Small.{u} (Rungs.Cell K)] (c : Caps K) {x : ConeData d 0}
include c

theorem detect_flat (hx : IsColimitVertex d x) (ht : flat T) {f b : tip x ⟶ T}
    (h : ∀ j, gen (leg x j ≫ f) = gen (leg x j ≫ b)) : gen f = gen b := by
  obtain ⟨a,ha,pa⟩ := post x f
  obtain ⟨v',hc,pc⟩ := post x b
  have localEdge (i : Slots K) :
      ∃ w : ConeData ((panel i).ι ≫ d) 1,
        (under _).δ 1 w = (restrict (panel i).ι rfl).app _ ((under d).δ 0 a) ∧
        (under _).δ 0 w = (restrict (panel i).ι rfl).app _ ((under d).δ 0 v') ∧
        w.tip = edge (𝟙 T) := by
    let p := (c i).some
    let j := p.top
    obtain ⟨u,l,hu⟩ := readPost j ha rfl pa
    obtain ⟨v,r,hv⟩ := readPost j hc rfl pc
    erw [← p.reach_end ((under d).δ 0 a),← p.reach_end ((under d).δ 0 v')]
    apply Windows.cross _ _ ((p.reach_start _).trans (p.reach_start _).symm)
      _ _ (hu.trans ((h j).trans hv.symm))
    · exact l
    exact r
  choose w l r v using localEdge
  let data : Windows.Local panel ((under d).δ 0 a) ((under d).δ 0 v') T :=
    ⟨covers,w,v,l,r⟩
  obtain ⟨z,u,q,t⟩ := data.global_edge nested ht
  have base : Assembly.Anchored ((under d).δ 1 a) := ha.symm ▸ Assembly.anchored_of_initial hx
  obtain ⟨y,i,j,p⟩ := Assembly.Frame.triangle (B := under d) a v' z base
    (hc.trans ha.symm) q.symm u.symm
  have eq := gen_triangle f (𝟙 T) b y.tip
    ⟨(congrArg ConeData.tip i).trans pa,(congrArg ConeData.tip p).trans t,
      (congrArg ConeData.tip j).trans pc⟩
  rw [← gen_comp,comp_id] at eq
  exact eq.symm

theorem detect (hx : IsColimitVertex d x) {f b : tip x ⟶ T}
    (h : ∀ j, gen (leg x j ≫ f) = gen (leg x j ≫ b)) : gen f = gen b := by
  apply cancel_model
  apply detect_flat c hx (fun _ _ => rfl)
  intro j
  rw [← assoc,← assoc,gen_comp (_ ≫ _),gen_comp (leg x j ≫ b),h j]

end GLCFoundations.ApexGlue
