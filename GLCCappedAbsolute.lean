import GLCFixedContract

/-! A cone on the identity of the indexing shape makes existing colimits absolute.
The split triangle lives upstairs in the full join cocone category. -/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones Assembly
open Spaces (push applyCone)
variable {K S T : SSet.{u+1}} {d : K ⟶ S} {x : ConeData d 0}

theorem round {B : SSet.{u+1}} {x : B _⦋0⦌} (h : Anchored x)
    (a b : B _⦋1⦌) (i : B.δ 1 a = x) (j : B.δ 0 a = B.δ 1 b) (k : B.δ 0 b = x) :
    ∃ z : B _⦋2⦌, B.δ 2 z = a ∧ B.δ 1 z = B.σ 0 x ∧ B.δ 0 z = b :=
  Frame.triangle a (B.σ 0 x) b (by unfold src; rw [i]; exact h)
    ((Fixed.reflexive B x 1).trans i.symm) ((Fixed.reflexive B x 0).trans k.symm) j

theorem split (c : EndCap (𝟙 K)) (h : IsColimitVertex d x) :
    ∃ a : ConeData d 2, (under d).δ 0 a = c.reach x ∧
      (under d).δ 1 a = (under d).σ 0 x := by
  have hx := anchored_of_initial h
  obtain ⟨f,l,r⟩ := hx.edge (c.baseCone d)
  obtain ⟨w,_,e,b⟩ := round hx f (c.reach x) l
    (r.trans (c.reach_start x).symm) (c.reach_end x)
  exact ⟨w,b,e⟩

theorem reach_image (p : S ⟶ T) (c : EndCap (𝟙 K)) :
    applyCone p (c.reach x) = c.reach (applyCone p x) := by
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t y
  exact congrFun (p.naturality (FieldStages.Weights.Telescope.Idem.Transfer.pair
    t.unop.len).op) (x.cells.app _ (c.add (n := t.unop.len) y))

theorem absolute [SSet.Quasicategory T] (p : S ⟶ T)
    (c : EndCap (𝟙 K)) (h : IsColimitVertex d x) :
    IsColimitVertex (d ≫ p) (applyCone p x) := by
  obtain ⟨a,i,j⟩ := split c h
  refine Fixed.initial c _ (applyCone p a) ?_ ?_
  · exact (congrFun ((push p d).naturality (SimplexCategory.δ 0).op) a).symm.trans
      ((congrArg ((push p d).app _) i).trans (reach_image p c))
  exact (congrFun ((push p d).naturality (SimplexCategory.δ 1).op) a).symm.trans
    ((congrArg ((push p d).app _) j).trans
      (congrFun ((push p d).naturality (SimplexCategory.σ 0).op) x))

/-- Preservation can be checked on a single universal cocone. -/
theorem change [SSet.Quasicategory T] (p : S ⟶ T) {y : ConeData d 0}
    (hx : IsColimitVertex d x) (hy : IsColimitVertex d y)
    (a : IsColimitVertex (d ≫ p) (applyCone p x)) :
    IsColimitVertex (d ≫ p) (applyCone p y) := by
  have u := anchored_of_initial hx
  have v := anchored_of_initial hy
  obtain ⟨f,i,j⟩ := u.edge y
  obtain ⟨g,l,r⟩ := v.edge x
  obtain ⟨z,b,e,c⟩ := round u f g i (j.trans l.symm) r
  obtain ⟨w,h,q,t⟩ := round v g f l (r.trans i.symm) j
  change (under d).δ 1 f = x at i
  let m := push p d
  let n := m ≫ target (d ≫ p)
  have eq (z : (under d) _⦋2⦌) (i : Fin 3) :
      T.δ i (n.app _ z) = n.app _ ((under d).δ i z) :=
    (congrFun (n.naturality (SimplexCategory.δ i).op) z).symm
  have id (z : (under d) _⦋0⦌) :
      n.app _ ((under d).σ 0 z) = T.σ 0 (n.app _ z) :=
    congrFun (n.naturality (SimplexCategory.σ 0).op) z
  have hf : Cylinder.Witness T (n.app _ f) := by
    refine ⟨n.app _ z,n.app _ w,?_,?_,?_,?_,?_⟩
    · rw [eq,b]
    · rw [eq,t]
    · rw [eq,eq,c,h]
    · rw [eq,e,id,← show n.app _ ((under d).δ 1 f) = T.δ 1 (n.app _ f) from
        congrFun (n.naturality (SimplexCategory.δ 1).op) f,i]
    rw [eq,q,id,← show n.app _ ((under d).δ 0 f) = T.δ 0 (n.app _ f) from
      congrFun (n.naturality (SimplexCategory.δ 0).op) f,j]
  have left : (under (d ≫ p)).δ 1 (m.app _ f) = applyCone p x :=
    (congrFun (m.naturality (SimplexCategory.δ 1).op) f).symm.trans (congrArg (m.app _) i)
  have right : (under (d ≫ p)).δ 0 (m.app _ f) = applyCone p y :=
    (congrFun (m.naturality (SimplexCategory.δ 0).op) f).symm.trans (congrArg (m.app _) j)
  rw [← right]
  exact Cylinder.push_initial (target _) (target_lifts _) _ hf (left.symm ▸ a)

end GLCFoundations.FilteredField.Capped
