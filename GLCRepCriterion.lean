import GLCRepDetect
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Presentation
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule PathExtension EndpointPath
open Cocones.Assembly Transport
variable {k : Type u} [Field k] (X : Ch k) {A B : Ch k} {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
open CategoryTheory.Category
open Mapping (maps Space total leg erasedColimit erased compareMap)
open ConeTrack (rightMaps rightIso)
variable (A : Ch k)

def Tests (A : Ch k) : Prop := ∀ X : Ch k,
  ∃ r : rightMaps k X A ⟶ families X A,
    (∃ H : families X A ⊗ I ⟶ families X A,
      endpoint _ 0 ≫ H = 𝟙 _ ∧ endpoint _ 1 ≫ H = induced X A ≫ r) ∧
    (∃ K : rightMaps k X A ⊗ I ⟶ rightMaps k X A,
      endpoint _ 0 ≫ K = 𝟙 _ ∧ endpoint _ 1 ≫ K = r ≫ induced X A)

def atId (H : rightMaps k X X ⊗ I ⟶ rightMaps k X X) : (rightMaps k X X) _⦋1⦌ :=
  H.app _ ((rightMaps k X X).σ 0 (identityPoint X),ULift.up (𝟙 ⦋1⦌))

theorem atId_face (H : rightMaps k X X ⊗ I ⟶ rightMaps k X X) (i : Fin 2) :
    (rightMaps k X X).δ i (atId X H) = (endpoint _ i.rev ≫ H).app _ (identityPoint X) := by
  have h : I.map (SimplexCategory.δ i).op (ULift.up (𝟙 _)) = Span.clock (op ⦋0⦌) i.rev := by
    apply ULift.ext
    change (_ : ⦋0⦌ ⟶ ⦋1⦌) = _
    ext j : 3;fin_cases j;fin_cases i <;> rfl
  have e : (rightMaps k X X).δ i ((rightMaps k X X).σ 0 (identityPoint X)) = identityPoint X := by
    fin_cases i
    · exact congrFun ((rightMaps k X X).δ_comp_σ_self (i := (0 : Fin 1))) (identityPoint X)
    exact congrFun ((rightMaps k X X).δ_comp_σ_succ (i := (0 : Fin 1))) (identityPoint X)
  refine (congrFun (H.naturality (SimplexCategory.δ i).op)
    ((rightMaps k X X).σ 0 (identityPoint X),ULift.up (𝟙 _))).symm.trans ?_
  exact congrArg (H.app _) (Prod.ext e h)


theorem detects (z : (families X X) _⦋0⦌) (p : (rightMaps k X X) _⦋1⦌)
    (l : (rightMaps k X X).δ 1 p = identityPoint X)
    (r : (rightMaps k X X).δ 0 p = (induced X X).app _ z) :
    PerfectNerve.Good X := by
  have w := read_path X X p
  obtain ⟨b,h⟩ := family_support X X z
  rw [l,r,read_identity,← h] at w
  change Nonempty (Homotopy
    (readVertex X ((embedAt X X b ≫ induced X X).app _ ((projectAt X X b).app _ z))) (𝟙 X)) at w
  rw [induced_leg,read_post] at w
  exact (perfect_iff_retract X).mpr ⟨b,_,w⟩

/-- Testing just these presentations already characterizes perfect objects.
Only the target-side cylinder at A itself is used for necessity. -/
theorem perfect_iff_tests : PerfectNerve.Good A ↔ Tests A := by
  refine ⟨fun a Y => ⟨inverse Y a,compactness Y a⟩,fun h => ?_⟩
  obtain ⟨r,_,H,l,g⟩ := h A
  refine detects A (r.app _ (identityPoint A)) (atId A H) ?_ ?_
  · exact (atId_face A H 1).trans (congrFun (NatTrans.congr_app l _) _)
  exact (atId_face A H 0).trans (congrFun (NatTrans.congr_app g _) _)

end GLCFoundations.FieldStages.Weights.Presentation
