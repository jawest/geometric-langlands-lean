import GLCSwitchFaces

/-! Homotopies between the two resets are chosen on the ambient probe and restrict simultaneously. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

open HigherRight MonoidalCategory PathExtension EndpointPath
open CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open SimplicialModule
open FieldStages.Mapping (Space)
variable {K L : SSet.{u+1}}

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k
variable {U V W Q : Ch k} {w : Track f g l}


namespace Moving
variable {p n : ℕ}

namespace Selection

def forgetTime (X : SSet.{u}) : X ⊗ I ⟶ X where
  app _ z := z.1
  naturality _ _ _ := rfl

theorem same_projection {B X Y : SSet.{u}} {p : X ⟶ Y} (h : Covers p)
    (a b : B ⟶ X) (e : a ≫ p = b ≫ p) :
    ∃ H : B ⊗ I ⟶ X, PathExtension.endpoint _ 0 ≫ H = a ∧ PathExtension.endpoint _ 1 ≫ H = b ∧
      H ≫ p = forgetTime _ ≫ a ≫ p := by
  let z : Fin 2 → (B ⟶ X) := Fin.cases a (fun _ => b)
  have q (j : Fin 2) : z j ≫ p = PathExtension.endpoint _ j ≫ forgetTime _ ≫ a ≫ p := by
    rw [← assoc,show PathExtension.endpoint B j ≫ forgetTime B = 𝟙 _ from rfl,id_comp]
    fin_cases j
    · rfl
    exact e.symm
  obtain ⟨H,w,v⟩ := h.cylinder _ z q
  exact ⟨H,v 0,v 1,w⟩

variable {J : Type u} [PartialOrder J] {D : J ⥤ Ch k} {d : J → Frame T p}
  (x y z : Selection D d)

theorem retract (i : J) :
    ∃ H : x.stages.obj i ⊗ I ⟶ x.stages.obj i, PathExtension.endpoint _ 0 ≫ H = 𝟙 _ ∧
      PathExtension.endpoint _ 1 ≫ H = ((x.switchTo y) ≫ (y.switchTo x)).app i ∧
      H ≫ x.project.app i = forgetTime _ ≫ x.project.app i := by
  have e : 𝟙 _ ≫ x.project.app i =
      ((x.switchTo y) ≫ (y.switchTo x)).app i ≫ x.project.app i := by
    rw [switch_comp,id_comp]
    exact (NatTrans.congr_app (x.switch_over x) i).symm
  obtain ⟨H,a,b,h⟩ := same_projection ((d i).cover (D.obj i)) _ _ e
  exact ⟨H,a,b,by rw [id_comp] at h; exact h⟩

open Marked

theorem face_paths (i : J) :
    ∃ H : ∀ a : Marked p, R T (D.obj i) ⊗ I ⟶ (Marked.face (d i) a).space (D.obj i),
      (∀ a, PathExtension.endpoint _ 0 ≫ H a = (induced x a).lift i ∧
        PathExtension.endpoint _ 1 ≫ H a = (induced y a).lift i ∧
        H a ≫ (Marked.face (d i) a).observe (D.obj i) = forgetTime _) ∧
      ∀ {a b : Marked p} (f : a ⟶ b), H a ≫ (cut (d i) f).restrict (D.obj i) = H b := by
  obtain ⟨H,u,v,h⟩ := same_projection ((d i).cover (D.obj i)) (x.lift i) (y.lift i)
    ((x.law i).trans (y.law i).symm)
  refine ⟨fun a => H ≫ (ambient (d i) a).restrict _,?_,?_⟩
  · intro a
    exact ⟨by rw [← assoc,u];rfl,by rw [← assoc,v];rfl,
      by rw [assoc,Frame.Cut.observe,h,x.law,comp_id]⟩
  intro a b f
  rw [assoc,via]

def pulled {X Y : SSet.{u}} (p : X ⟶ Y) (h : Y ⊗ I ⟶ X) : X ⊗ I ⟶ X :=
  (p ▷ I) ≫ h

theorem pulled_end {X Y : SSet.{u}} {h : Y ⊗ I ⟶ X} (p : X ⟶ Y)
    {s : Y ⟶ X} {j : Fin 2} (e : PathExtension.endpoint _ j ≫ h = s) :
    PathExtension.endpoint _ j ≫ pulled p h = p ≫ s := by
  unfold pulled
  rw [← assoc,show PathExtension.endpoint X j ≫ (p ▷ I) =
    p ≫ PathExtension.endpoint _ j from rfl,assoc,e]

theorem pulled_over {X Y : SSet.{u}} {h : Y ⊗ I ⟶ X} (p : X ⟶ Y)
    (e : h ≫ p = forgetTime _) : pulled p h ≫ p = forgetTime _ ≫ p := by
  unfold pulled
  rw [assoc,e]
  rfl

theorem pulled_natural {X Y Z : SSet.{u}} {h : Y ⊗ I ⟶ X} {g : Y ⊗ I ⟶ Z}
    {p : X ⟶ Y} {q : Z ⟶ Y} (f : X ⟶ Z) (v : f ≫ q = p) (e : h ≫ f = g) :
    pulled p h ≫ f = (f ▷ I) ≫ pulled q g := by
  subst p g
  unfold pulled
  rw [assoc,← assoc (f ▷ I)]
  rfl

theorem reset_paths (i : J) :
    ∃ H : ∀ a : Marked p, (Marked.face (d i) a).space (D.obj i) ⊗ I ⟶
        (Marked.face (d i) a).space (D.obj i),
      (∀ a, PathExtension.endpoint _ 0 ≫ H a = ((switchFaces x x).app a).app i ∧
        PathExtension.endpoint _ 1 ≫ H a = ((switchFaces x y).app a).app i ∧
        H a ≫ (Marked.face (d i) a).observe (D.obj i) =
          forgetTime _ ≫ (Marked.face (d i) a).observe (D.obj i)) ∧
      ∀ {a b : Marked p} (f : a ⟶ b),
        H a ≫ (cut (d i) f).restrict (D.obj i) =
          ((cut (d i) f).restrict (D.obj i) ▷ I) ≫ H b := by
  obtain ⟨h,w,q⟩ := x.face_paths y i
  refine ⟨fun a => pulled ((Marked.face (d i) a).observe (D.obj i)) (h a),?_,?_⟩
  · intro a
    exact ⟨pulled_end _ (w a).1,pulled_end _ (w a).2.1,pulled_over _ (w a).2.2⟩
  intro a b f
  exact pulled_natural _ ((cut (d i) f).observe _) (q f)

end Selection

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
