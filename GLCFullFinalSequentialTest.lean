import GLCFullFinalSequential
import GLCFullFinalDecoration

/-! A non-strict sequential row in a filtered category with uncountably
many isomorphism classes. The diagram sees parallel arrows off the row. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
namespace GLCFoundations.FullFinal.Sequential.Check
open CoherentNerve FieldStages.Weights
open CoherentNerve.Cocones (ConeData IsColimitVertex)
open scoped Classical FieldStages.Weights
open TerminalRow.Check (Factor live endPt Site finalPoint)
open TerminalRow.Mixed (enhanced erase separates)
open FiberCone.Cospan (line)
open FilteredField (shape interval)
open Square.Rational (N)
open Test (Index)
attribute [local instance high] Preorder.smallCategory

abbrev C := Factor × Set ℕ
abbrev J := ℕ × C
abbrev topPoint : C := (endPt,⊤)
def terminal : IsTerminal topPoint :=
  IsTerminal.ofUniqueHom (fun x => (finalPoint.from x.1,homOfLE le_top))
    (fun _ _ => Prod.ext (finalPoint.hom_ext _ _) (Subsingleton.elim _ _))

theorem filtered : IsFiltered J := by infer_instance

theorem uncountable (c : ℕ → J) : ¬ ∀ x : J, ∃ n, Nonempty (x ≅ c n) := by
  intro h
  let S := {n : ℕ | n ∉ (c n).2.2}
  obtain ⟨n,⟨e⟩⟩ := h (0,live,S)
  have a : S = (c n).2.2 := le_antisymm (leOfHom e.hom.2.2) (leOfHom e.inv.2.2)
  have b : n ∈ S ↔ n ∉ S := by
    change n ∉ (c n).2.2 ↔ n ∉ S
    rw [a]
  exact iff_not_self b

/-- After the triangle, record the finite part of the set visible at time n. -/
def sample (n : ℕ) (s : Set ℕ) : Index :=
  (⟨min n 3,by omega⟩,((Finset.range (n-2)).filter (· ∈ s)).image (fun i => ({i} : Set ℕ)))

def first : J ⥤ Index where
  obj x := sample x.1 x.2.2
  map {x y} f := homOfLE (by
    have a : x.1 ≤ y.1 := leOfHom f.1
    have b : x.2.2 ≤ y.2.2 := leOfHom f.2.2
    refine ⟨show min x.1 3 ≤ min y.1 3 from min_le_min_right _ a,?_⟩
    apply Finset.image_mono
    intro i h
    obtain ⟨r,s⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.range_mono (Nat.sub_le_sub_right a 2) r,b s⟩)

abbrev view : J ⥤ Site :=
  first.prod' (CategoryTheory.Prod.snd ℕ C ⋙ CategoryTheory.Prod.fst Factor (Set ℕ))

abbrev readout := SSet.uliftFunctor.{1}.map (nerveMap view)
abbrev diagram := readout ≫ enhanced (Test.exampleAt 1)

abbrev walk : (shape ℕ) _⦋2⦌ := ULift.up (ComposableArrows.mk₂
  (homOfLE (show 0 ≤ (1 : ℕ) by decide)) (homOfLE (show 1 ≤ (2 : ℕ) by decide)))

theorem triangle (v : ComposableArrows (Ch ℚ) 2) :
    (TerminalRow.row ℕ topPoint ≫ diagram).app _ walk ≠ strict v := by
  have a : (TerminalRow.row ℕ topPoint ≫ readout).app _ walk =
      TerminalRow.Check.lastRow.app _ (Test.flag ∅) := by
    apply ULift.ext
    refine ComposableArrows.ext ?_ (fun _ _ => ?_)
    · intro i; fin_cases i <;> rfl
    · apply Prod.ext
      · exact Subsingleton.elim _ _
      · exact finalPoint.hom_ext _ _
  change (enhanced (Test.exampleAt 1)).app _ ((TerminalRow.row ℕ topPoint ≫ readout).app _ walk) ≠ _
  rw [a]
  change (TerminalRow.Check.lastRow ≫ enhanced (Test.exampleAt 1)).app _ (Test.flag ∅) ≠ _
  rw [erase]
  exact Test.nonstrict (Test.family 1).choose (by decide : (1 : ℚ) ≠ 0) ∅ v

abbrev stage (i : ℕ) : J := (i,live,⊤)
def step (f : line ⟶ line) : stage 0 ⟶ stage 1 :=
  (homOfLE (by decide : 0 ≤ (1 : ℕ)),f,𝟙 _)

def kill : stage 1 ⟶ ((1,topPoint) : J) := (𝟙 _,finalPoint.from _,𝟙 _)

theorem signed :
    diagram.app _ (interval (step (-(𝟙 line)))) ≠ diagram.app _ (interval (step (𝟙 line))) ∧
    step (-(𝟙 line)) ≫ kill = step (𝟙 line) ≫ kill := by
  have a (f : line ⟶ line) : readout.app _ (interval (step f)) = interval
      (TerminalRow.Check.step (first.map (step (𝟙 line))) f) := by
    refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_)
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  refine ⟨?_,Prod.ext rfl (Prod.ext (finalPoint.hom_ext _ _) rfl)⟩
  intro h
  change (enhanced _).app _ (readout.app _ (interval (step (-(𝟙 line))))) =
    (enhanced _).app _ (readout.app _ (interval (step (𝟙 line)))) at h
  rw [a,a] at h
  exact TerminalRow.Check.sign (separates (Test.exampleAt 1) _ h)

/-- No literal simplicial factorization through the nerve of any
small partial order, even via a non-functorially supplied first map. -/
theorem noFactor {P : Type} [PartialOrder P] (g : shape J ⟶ shape P)
    (d : shape P ⟶ N) (e : diagram = g ≫ d) : False := by
  let x := interval (step (-(𝟙 line)))
  let y := interval (step (𝟙 line))
  have endpoints (i : Fin 2) : (shape P).δ i (g.app _ x) = (shape P).δ i (g.app _ y) := by
    have a : (shape J).δ i x = (shape J).δ i y := by
      fin_cases i <;> exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    exact ((congrFun (g.naturality (SimplexCategory.δ i).op) x).symm.trans
      (congrArg (g.app _) a)).trans (congrFun (g.naturality (SimplexCategory.δ i).op) y)
  have r : g.app _ x = g.app _ y := by
    let v := fun z : (shape P) _⦋0⦌ => z.down.obj 0
    exact ULift.ext _ _ (ComposableArrows.ext₁ (congrArg v (endpoints 1))
      (congrArg v (endpoints 0)) (Subsingleton.elim _ _))
  apply signed.1
  rw [e]
  exact congrArg (d.app _) r

/-- The same diagram admits a universal cocone, and all choices work. -/
theorem automatic :
    (∃ x : ConeData diagram 0, IsColimitVertex diagram x) ∧
    ∀ x : ConeData diagram 0, IsColimitVertex diagram x →
      ∀ A : Ch ℚ, PerfectNerve.Good A →
        IsColimitVertex (diagram ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  obtain ⟨⟨x,_,h⟩,p⟩ := Sequential.product terminal diagram
  exact ⟨⟨x,h⟩,p⟩

end GLCFoundations.FullFinal.Sequential.Check
