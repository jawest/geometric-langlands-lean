import GLCWindowGlueSections
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.WindowGlue
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Neighborhood (Window coneCondition)
open Overlap (view seen cut)
open SpaceBridge (Out)
variable {K S X P Y : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable [SSet.Quasicategory K] (h : coneCondition K) {d : K ⟶ S}

def origin : Window K := (Neighborhood.upper h (fun a : Empty => nomatch a)).choose

namespace Family
variable (x : Family d n)

include h in
theorem tip_eq (i j : Window K) : (x.part i).tip = (x.part j).tip := by
  obtain ⟨k,p,q⟩ := Neighborhood.directed h i j
  have a : (x.part k).tip = (x.part i).tip :=
    congrArg ConeData.tip (x.agree (show i ≤ k from p))
  exact a.symm.trans (congrArg ConeData.tip (x.agree (show j ≤ k from q)))

omit [SSet.Quasicategory K] in
theorem up {i j : Window K} (e : i ≤ j) {a : K.obj t}
    (p : a ∈ i.val.obj t) (q : a ∈ j.val.obj t) :
    (x.part i).cells.app t ⟨a,p⟩ = (x.part j).cells.app t ⟨a,q⟩ :=
  congrArg (fun z : ConeData (i.val.ι ≫ d) n => z.cells.app t ⟨a,p⟩) (x.agree e).symm

include h in
theorem agree_cell {i j : Window K} {a : K.obj t}
    (p : a ∈ i.val.obj t) (q : a ∈ j.val.obj t) :
    (x.part i).cells.app t ⟨a,p⟩ = (x.part j).cells.app t ⟨a,q⟩ := by
  obtain ⟨k,r,s⟩ := Neighborhood.directed h i j
  exact (up x (show i ≤ k from r) p (r t p)).trans (up x (show j ≤ k from s) q (s t q)).symm

include h in
/-- Equality as entire cone simplices over the intersection. The
intersection need not itself be a window. -/
theorem overlap (i j : Window K) :
    (restrict (Neighborhood.inc (inf_le_left : i.val ⊓ j.val ≤ i.val))
      (d:=i.val.ι ≫ d) (e:=(i.val ⊓ j.val).ι ≫ d) rfl).app _ (x.part i) =
    (restrict (Neighborhood.inc (inf_le_right : i.val ⊓ j.val ≤ j.val))
      (d:=j.val.ι ≫ d) (e:=(i.val ⊓ j.val).ι ≫ d) rfl).app _ (x.part j) := by
  apply ConeData.ext
  · exact tip_eq h x i j
  apply NatTrans.ext
  funext t a
  exact agree_cell h x (i:=i) (j:=j) a.property.1 a.property.2

def cell (a : K.obj t) : (mixed S n).obj t :=
  (x.part (Neighborhood.covers h t a).choose).cells.app t
    ⟨a,(Neighborhood.covers h t a).choose_spec⟩

theorem cell_eq (i : Window K) {a : K.obj t} (p : a ∈ i.val.obj t) :
    cell h x a = (x.part i).cells.app t ⟨a,p⟩ :=
  agree_cell h x (i:=(Neighborhood.covers h t a).choose) (j:=i) (Neighborhood.covers h t a).choose_spec p

def glue : ConeData d n where
  tip := (x.part (origin h)).tip
  cells := {
    app _ a := cell h x a
    naturality i j θ := by
      funext a
      obtain ⟨l,p⟩ := Neighborhood.covers h i a
      change cell h x (K.map θ a) = (mixed S n).map θ (cell h x a)
      rw [cell_eq h x l (l.val.map θ p),cell_eq h x l p]
      exact congrFun ((x.part l).cells.naturality θ) ⟨a,p⟩ }
  base := by
    apply NatTrans.ext
    funext t a
    obtain ⟨l,p⟩ := Neighborhood.covers h t a
    change (diagram S n).app t (cell h x a) = _
    rw [cell_eq h x l p]
    exact congrFun (NatTrans.congr_app (x.part l).base _) ⟨a,p⟩
  tail := by
    apply NatTrans.ext
    funext t a
    obtain ⟨l,p⟩ := Neighborhood.covers h t a
    change (apex S n).app t (cell h x a) = _
    rw [cell_eq h x l p]
    exact (congrFun (NatTrans.congr_app (x.part l).tail _) ⟨a,p⟩).trans (tip_eq h x l _)

end Family

end GLCFoundations.WindowGlue
