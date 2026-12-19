import GLCProbeRelative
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

def backwards (A : M.Subcomplex) : (reverse M).Subcomplex where
  obj := A.obj
  map φ := A.map (Cylinder.revMap φ)

def read {W : SSet.{u+1}} {q z : W _⦋0⦌}
    (f : reverse M ⟶ At (W := W) q z) : M ⟶ Right.space (S := W) q z where
  app t x := unpack (W := W) (f.app t x)
  naturality := by
    intro t s φ
    funext x
    have h : (reverse M).map (Cylinder.revMap φ) x = M.map φ x :=
      congrArg (fun a => M.map a x) (rev_rev φ)
    change unpack (W := W) (f.app s (M.map φ x)) = _
    rw [← h]
    refine (congrArg (unpack (W := W)) (congrFun (f.naturality (Cylinder.revMap φ)) x)).trans
      ((unpack_map _ _).trans ?_)
    rw [rev_rev]
    rfl

/-- Precomposition in the actual right space. Reverse time so that
transport in the slice starts at the restriction of the global family. -/
def Pre {q : ConeData (r ≫ d) 0} (e : ConeData (r ≫ d) 1)
    (m : M ⟶ Out b y) (n : M ⟶ Out q ((R).app _ y)) : Prop :=
  ∃ F : reverse M ⊗ 𝕀 ⟶ SliceAt (W := WW) ((R).app _ y),
    (∀ t x i, (proj (W := WW) ((R).app _ y)).app t (F.app t (x,i)) =
      route (X := reverse WW) e i) ∧
    (∀ t x, (F.app t (x,Span.clock t 0)).val = (R).app _ (m.app t x).val) ∧
    ∀ t x, (F.app t (x,Span.clock t 1)).val = (n.app t x).val

/-- The specified diagonal is used even when it is not an identity. -/
theorem transport [SSet.Quasicategory S] (c : EndCap r) (y : ConeData d 0)
    (a : ConeData (r ≫ d) 2) (h : (WW).δ 0 a = c.reach b)
    (l : (WW).δ 1 a = e) :
    ∃ (W : reverse (Out b y) ⊗ 𝕀 ⟶ SliceAt (W := WW) ((R).app _ y))
      (k : 𝟙_ SSet ⟶ At (W := WW) ((WW).δ 1 e) ((R).app _ y)),
      (∀ t x i, (proj (W := WW) ((R).app _ y)).app t (W.app t (x,i)) =
        route (X := reverse WW) e i) ∧
      (∀ t x, (W.app t (x,Span.clock t 0)).val = (R).app _ x.val) ∧
      ∀ t x, W.app t (x,Span.clock t 1) = (k.app t PUnit.unit).val := by
  letI := Assembly.under_quasi (r ≫ d)
  letI := reverse_quasi (WW)
  let z := (R).app _ y
  let p := proj (W := WW) z
  let f := Fixed.travel c b y
  have ha : (reverse WW).δ 1 a = e := (reverse_face (S := WW) 1 a).trans l
  have hb : (reverse WW).δ 2 a = c.reach b := (reverse_face (S := WW) 2 a).trans h
  have v : (reverse WW).δ 0 ((reverse WW).δ 2 a) = c.baseCone d := by
    rw [hb,reverse_face];exact c.reach_start b
  have hf (t) (x : (reverse (Out b y)).obj t) (i : EndpointPath.I.{u+1}.obj t) :
      p.app t (f.app t (x,i)) = route (X := reverse WW) ((reverse WW).δ 2 a) i := by
    rw [hb]; exact Fixed.travel_route c (b := b) (y := y) x i
  let m := inside (PathExtension.endpoint _ 0 ≫ f)
    (p := p) (fun t x => (hf t x _).trans (route_start rfl))
  obtain ⟨W,k,w,d₀,d₁⟩ := diagonal (Cylinder.out_left (X := reverse WW) z) a m f hf
    (fun _ _ => rfl) (Fixed.stop c y) (by rw [v]; exact Fixed.stop_route c y)
    (fun t x => Subtype.ext (prism_zero c (n := t.unop.len) (b := b) (y := y) x))
  have eq : (reverse WW).δ 0 ((reverse WW).δ 1 a) = (WW).δ 1 e := by
    rw [ha,reverse_face];rfl
  rw [ha] at w
  let k2 : 𝟙_ SSet ⟶ At (W := WW) ((WW).δ 1 e) z :=
    inside (k ≫ (fiber p ((reverse WW).δ 0 ((reverse WW).δ 1 a))).ι) (by
      intro t x; rw [← eq]; exact (k.app t x).property)
  refine ⟨W,k2,w,?_,d₁⟩
  intro t x
  rw [d₀]
  exact prism_one c (n := t.unop.len) (b := b) (y := y) x

end GLCFoundations.FilteredField.Probe
