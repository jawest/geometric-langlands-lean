import GLCFullFinalMixed

/-! A test for all supplied colimit cocones on one fixed index.
The test diagrams can be required to distinguish the parallel arrows. -/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FullFinal
open CoherentNerve Cocones FieldStages.Weights FiniteSubcomplex DirectFinal
open scoped FieldStages.Weights

/-- The comparison need not use a specified lift or any agreement
of the two cocones. Only the diagrams agree on the common row. -/
theorem probeWitness {K L J : SSet.{u+1}} {k : Type u} [Field k]
    {i : L ⟶ K} {j : L ⟶ J} (a : FinalSections i) (b : FinalSections j)
    {d : K ⟶ ambient k} {e : J ⟶ ambient k} (q : j ≫ e = i ≫ d)
    {x : ConeData d 0} (hx : IsColimitVertex d x) (p : ambient k ⟶ Spaces.nerve.{u}) :
    IsColimitVertex (d ≫ p) (Spaces.applyCone p x) ↔
      ∃ y : ConeData e 0, IsColimitVertex e y ∧
        IsColimitVertex (e ≫ p) (Spaces.applyCone p y) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  obtain ⟨m,_,_,c⟩ := FullFinal.compare a b q
  have h := (c x).1.mpr hx
  constructor
  · exact fun hp => ⟨m.app _ x,h,(c x).2 p |>.mpr hp⟩
  rintro ⟨y,hy,hp⟩
  exact ((c x).2 p).mp (Envelope.transfer p hy h hp)

namespace TerminalRow.Mixed
open Check (Site step entry lastRow)
open FiberCone.Cospan (line)
open Test (Index)
open FilteredField (shape interval)
open Square.Rational (N)
open scoped Classical
attribute [local instance high] Preorder.smallCategory
attribute [local instance] Test.filtered

/-- On this index it suffices to test enhanced diagrams. Only one
preserved witness per test diagram with a colimit is required. -/
theorem enhanced_iff (A : Ch ℚ) :
    (∀ (D : shape Site ⟶ N) (x : ConeData D 0), IsColimitVertex D x →
      IsColimitVertex (D ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x)) ↔
    (∀ d : shape Index ⟶ N, (∃ z : ConeData (enhanced d) 0, IsColimitVertex _ z) →
      ∃ y : ConeData (enhanced d) 0, IsColimitVertex _ y ∧
        IsColimitVertex (enhanced d ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) y)) := by
  constructor
  · rintro h d ⟨z,hz⟩
    exact ⟨z,hz,h _ z hz⟩
  intro h D x hx
  letI : SSet.Quasicategory N := mappingNerve_quasicategory ℚ
  have a : FinalSections lastRow := sections Check.finalPoint Index
  have e := erase (lastRow ≫ D)
  apply (probeWitness a a e hx (Spaces.toSpaces A)).mpr
  obtain ⟨m,_,_,v⟩ := FullFinal.compare (d := D) a a e
  exact h _ ⟨m.app _ x,(v x).1.mpr hx⟩

/-- An equivalent test using just the observable injectivity condition.
No factorization or strictification of D is assumed. -/
theorem sensitive_iff (A : Ch ℚ) :
    (∀ (D : shape Site ⟶ N) (x : ConeData D 0), IsColimitVertex D x →
      IsColimitVertex (D ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x)) ↔
    (∀ D : shape Site ⟶ N, (∀ {p q : Index} (u : p ⟶ q),
      Function.Injective (fun f : line ⟶ line => D.app _ (interval (step u f)))) →
      ∀ x : ConeData D 0, IsColimitVertex D x →
        IsColimitVertex (D ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x)) := by
  refine ⟨fun h D _ => h D,fun h => (enhanced_iff A).mpr ?_⟩
  rintro d ⟨z,hz⟩
  exact ⟨z,hz,h _ (fun u => separates d u) z hz⟩

/-- For an arbitrary extension of the signed final row, preservation
holds for every universal cocone, including ones chosen independently. -/
theorem signedRow {D : shape Site ⟶ N} (e : entry ≫ D = entry ≫ both)
    {x : ConeData D 0} (hx : IsColimitVertex D x) (A : Ch ℚ) (good : PerfectNerve.Good A) :
    IsColimitVertex (D ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  obtain ⟨y,_,hy,h⟩ := Mixed.colimit
  exact (probeWitness Check.finalRow Check.finalRow e.symm hx (Spaces.toSpaces A)).mpr
    ⟨y,hy,h A good⟩

end TerminalRow.Mixed
end GLCFoundations.FullFinal
