import GLCViableChoice
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Viable
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open Legs (OnBoundary)


variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
  {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}
variable {u v x : Chart a α}

/-- Boundary lifting for the restriction to the old data implies
a single relative representative, even with infinitely many choices. -/
theorem one (p : u ≤ v) (h : Covers (shrink b y p.1)) :
    Few u v.dom := by
  refine ⟨v.dom ⊓ ⊥,?_,{v},?_,?_⟩
  · intro ι _ F _ U _
    exact ⟨Classical.arbitrary ι,fun _ _ z => False.elim z.2.2⟩
  · intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨p,(sup_eq_right.mpr p.1).symm⟩
  intro x l _ j
  refine ⟨v,Finset.mem_singleton_self _,j,?_⟩
  have k : u ≤ narrow x j := ⟨p.1,common l (narrow_le x j)⟩
  have e : (narrow x j).val ≫ shrink b y p.1 = v.val ≫ shrink b y p.1 :=
    (restrict_eq k).trans (restrict_eq p).symm
  have g := Legs.compare A h (𝟙 _) (a ≫ cut v.dom b y) (narrow x j).rel v.rel e
  rw [comp_id,comp_id,comp_id] at g
  exact g

variable [SSet.Quasicategory S]

/-- Stronger than choosing one viable extension. Every prescribed
extension over such a domain is again viable. -/
theorem preserve (r : Room u) (p : u ≤ v) (t : Testable v.dom)
    (h : Covers (shrink b y p.1)) : Room v := by
  intro W e
  obtain ⟨x,l,j⟩ := r _ (t.sup e)
  have i := le_sup_left.trans j
  have k : u ≤ narrow x i := ⟨p.1,common l (narrow_le x i)⟩
  have z : (narrow x i).val ≫ shrink b y p.1 = v.val ≫ shrink b y p.1 :=
    (restrict_eq k).trans (restrict_eq p).symm
  have g := Legs.compare A h (𝟙 _) (a ≫ cut v.dom b y) (narrow x i).rel v.rel z
  rw [comp_id,comp_id,comp_id] at g
  obtain ⟨w,q,m⟩ := exact_adjust (x:=x) (v:=v) ⟨i,g⟩
  exact ⟨w,q,by rw [m]; exact le_sup_right.trans j⟩

/-- A local geometric enlargement for an arbitrary viable chart.
The cap is only on the next domain and can change at each step. -/
theorem capped (r : Room u) {W : K.Subcomplex} (t : Testable W)
    {c : EndCap (𝟙 (W : SSet))} (h : Matching.Stable c u.dom) :
    (∃ v : Chart a α, u ≤ v ∧ v.dom = W) ∧
    (∀ v : Chart a α, u ≤ v → v.dom = W → Room v) := by
  obtain ⟨x,l,j⟩ := r _ t
  refine ⟨⟨narrow x j,⟨h.sub,common l (narrow_le x j)⟩,rfl⟩,?_⟩
  rintro v k rfl
  exact preserve r k t (Legs.tip_covers h b y)

theorem whole {c : EndCap (𝟙 ((⊤ : K.Subcomplex) : SSet))}
    (h : Matching.Stable c u.dom) :
    ∃ v : Chart a α, u ≤ v ∧ v.dom = ⊤ ∧ Room v := by
  let z : Legs.AtTip A (a ≫ cut ⊤ b y) (shrink b y h.sub) :=
    ⟨u.val,by rw [u.rel];rfl⟩
  obtain ⟨F,e,k⟩ := Legs.lift_tip (Legs.tip_covers h b y) z
  have eq (t) (x : P.obj t) := congrArg Subtype.val (congrFun (NatTrans.congr_app k t) x)
  let v : Chart a α := {
    dom := ⊤
    val := F
    tipEq := fun t x => (congrArg ConeData.tip (eq t x)).trans (u.tipEq t x)
    rel := e }
  refine ⟨v,⟨le_top,?_⟩,rfl,fun _ _ => ⟨v,le_rfl,le_top⟩⟩
  intro t x s a l _
  exact (congrFun (NatTrans.congr_app (congrArg ConeData.cells (eq t x)) s) ⟨a,l⟩).symm

end GLCFoundations.FilteredField.Viable
