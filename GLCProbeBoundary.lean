import GLCProbeTransport
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Probe
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open MonoidalCategory SpaceBridge
open CoherentNerve.Span (reverse clock)
open Cylinder (point route route_start route_end route_id advance fiber inside)
local notation "𝕀" => EndpointPath.I
variable {K L S M : SSet.{u+1}} {r : K ⟶ L} {d : L ⟶ S}
local notation "WW" => under (r ≫ d)
local notation "R" => Cocones.restrict (d := d) r rfl
variable {b y : ConeData d 0} {e : ConeData (r ≫ d) 1}
open Fixed (At SliceAt proj unpack unpack_map rev_rev)
open Reflection (reverse_face reverse_quasi)

/-- Test a comparison on all coherent targets, all parameter inclusions,
and all choices of transport. The conclusion is an extension in the
right mapping space itself, with both vertices fixed. -/
def Tested (b : ConeData d 0) (q : ConeData (r ≫ d) 0) (e : ConeData (r ≫ d) 1) : Prop :=
  ∀ (y : ConeData d 0) {P : SSet.{u+1}} (A : P.Subcomplex) (m : (A : SSet) ⟶ Out b y),
    (∃ n : (A : SSet) ⟶ Out q ((R).app _ y), Pre e m n) ∧
    ∀ n : (A : SSet) ⟶ Out q ((R).app _ y), Pre e m n →
      ∃ H : P ⟶ Out q ((R).app _ y), A.ι ≫ H = n

theorem boundary [SSet.Quasicategory S] (c : EndCap r) (q : ConeData (r ≫ d) 0)
    (a : ConeData (r ≫ d) 2) (h : (WW).δ 0 a = c.reach b)
    (l : (WW).δ 1 a = e) (s : (WW).δ 1 e = q) : Tested b q e := by
  subst q
  intro y P A m
  letI := Assembly.under_quasi (r ≫ d)
  letI := reverse_quasi (WW)
  let z := (R).app _ y
  let p := proj (W := WW) z
  obtain ⟨W,k,w,d₀,d₁⟩ := transport c y a h l
  let f : reverse (A : SSet) ⟶ reverse (Out b y) := {
    app := m.app
    naturality := fun _ _ φ => m.naturality (Cylinder.revMap φ) }
  let G := (f ▷ 𝕀) ≫ W
  constructor
  · refine ⟨read (W := WW) (M := (A : SSet))
      (ChosenFiniteProducts.toUnit _ ≫ k),G,fun t x i => w t (m.app t x) i,
      fun t x => d₀ t (m.app t x),?_⟩
    exact fun t x => congrArg Subtype.val (d₁ t (m.app t x))
  rintro n ⟨F,hF,lF,rF⟩
  have endAt : (reverse WW).δ 0 e = (WW).δ 1 e := reverse_face (S := WW) 0 e
  let v : 𝟙_ SSet ⟶ (fiber p ((reverse WW).δ 0 e) : SSet) :=
    inside (k ≫ (fiber p ((WW).δ 1 e)).ι) (by
      intro t x; rw [endAt]; exact (k.app t x).property)
  obtain ⟨H,hH⟩ := relative (Cylinder.out_left (X := reverse WW) z) e
    (backwards A) F G hF (fun t x i => w t (m.app t x) i)
    (fun t x => Subtype.ext ((lF t x).trans (d₀ t (m.app t x)).symm)) v
    (fun t x => d₁ t (m.app t x))
  let U : reverse P ⟶ At (W := WW) ((WW).δ 1 e) z :=
    inside (H ≫ (fiber p ((reverse WW).δ 0 e)).ι) (by
      intro t x; rw [← endAt]; exact (H.app t x).property)
  refine ⟨read (W := WW) U,?_⟩
  apply NatTrans.ext
  funext t x
  exact Subtype.ext ((congrArg Subtype.val (hH t x)).trans (rF t x))

end GLCFoundations.FilteredField.Probe
