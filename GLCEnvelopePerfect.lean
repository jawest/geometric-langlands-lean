import GLCEnvelopeClasses
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {X Y A : Ch k}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Cocones
open FieldStages.Weights (Direct.Data)
open FieldStages.Weights
open Spaces.Subsets (splice_sides sides)

open Spaces (applyCone toSpaces)
open CoherentNerve.Cocones.Assembly (target_lifts)

theorem witness_map {S T : SSet.{u}} (p : S ⟶ T) {e : S _⦋1⦌}
    (h : Cylinder.Witness S e) : Cylinder.Witness T (p.app _ e) := by
  obtain ⟨a,b,r,s,t,v,w⟩ := h
  have d {n : ℕ} (i : Fin (n+2)) (x : S _⦋n+1⦌) :
      T.δ i (p.app _ x) = p.app _ (S.δ i x) :=
    (congrFun (p.naturality (SimplexCategory.δ i).op) x).symm
  have g (x : S _⦋0⦌) : T.σ 0 (p.app _ x) = p.app _ (S.σ 0 x) :=
    (congrFun (p.naturality (SimplexCategory.σ 0).op) x).symm
  exact ⟨p.app _ a,p.app _ b,by rw [d,r],by rw [d,s],by rw [d,d,t],
    by rw [d,d,g,v],by rw [d,d,g,w]⟩

theorem transfer {K : SSet.{u+1}} {D : K ⟶ ambient k} {z y : ConeData D 0}
    (p : ambient k ⟶ Spaces.nerve.{u}) (hz : IsColimitVertex D z) (hy : IsColimitVertex D y)
    (h : IsColimitVertex (D ≫ p) (applyCone p z)) :
    IsColimitVertex (D ≫ p) (applyCone p y) := by
  letI := Spaces.quasicategory.{u}
  obtain ⟨a,i,j⟩ := Square.initial_edge hz y
  have u := (Telescope.Idem.Transfer.criterion hz i j).mp hy
  have v := witness_map p (ConeRotation.nerve_witness k a.tip u)
  have m (l : Fin 2) : (under (D ≫ p)).δ l ((Spaces.push p D).app _ a) =
      (Spaces.push p D).app _ ((under D).δ l a) :=
    (congrFun ((Spaces.push p D).naturality (SimplexCategory.δ l).op) a).symm
  have g := Cylinder.push_initial _ (target_lifts (D ≫ p)) ((Spaces.push p D).app _ a) v
  rw [m,m,i,j] at g
  exact g h

theorem perfect_colimit (X A : Ch k) (h : PerfectNerve.Good A) :
    IsColimitVertex (nerveDiagram X ≫ toSpaces A) (applyCone (toSpaces A) (canonical X)) := by
  letI := Spaces.quasicategory.{u}
  have w := (down_initial (canonical X)).mp (colimit X)
  have b := transfer (toSpaces A) (small_initial X) w (small_perfect X A h)
  exact (Envelope.initial_iff (d := nerveDiagram X ≫ toSpaces A) (e := Direct.diagram (pieces X) ≫ toSpaces A)
    (close X) rfl (applyCone (toSpaces A) (canonical X))).mpr b

end GLCFoundations.FiniteSubcomplex.Envelope
