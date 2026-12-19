import GLCFixedBack
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Fixed
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
open SpaceBridge
open MonoidalCategory
open CoherentNerve.Span (reverse)
open Cylinder (point route route_start route_end route_id advance fiber inside revTime revMap)
local notation "𝕀" => EndpointPath.I
variable {K L S : SSet.{u+1}} {r : K ⟶ L} (c : EndCap r) {d : L ⟶ S}
variable {b y : ConeData d 0}
local notation "WW" => under (r ≫ d)
local notation "R" => Cocones.restrict (d := d) r rfl

open Reflection (reverse_face reverse_quasi)

/-- The fixed-source correction works simultaneously on the entire outgoing
right space for every coherent target, including non-strict target tracks. -/
theorem rectified [SSet.Quasicategory S] (b y : ConeData d 0)
    (a : ConeData (r ≫ d) 2) (h : (WW).δ 0 a = c.reach b)
    (e : (WW).δ 1 a = (WW).σ 0 ((R).app _ b)) :
    ∃ (k : 𝟙_ SSet ⟶ At (W := WW) ((R).app _ b) ((R).app _ y))
      (H : reverse (Out b y) ⊗ 𝕀 ⟶ At (W := WW) ((R).app _ b) ((R).app _ y)),
      (∀ t x, H.app t (x,Span.clock t 1) = k.app t PUnit.unit) ∧
       ∀ t (x : (Out b y).obj t), (H.app t (x,Span.clock t 0)).val.val = (R).app _ x.val := by
  letI := Assembly.under_quasi (r ≫ d)
  letI := reverse_quasi (WW)
  let q := (R).app _ b
  let z := (R).app _ y
  let p := proj (W := WW) z
  let f := travel c b y
  have ha : (reverse WW).δ 1 a = (reverse WW).σ 0 q :=
    (reverse_face (S := WW) 1 a).trans (e.trans (reverse_id (W := WW) q).symm)
  have hb : (reverse WW).δ 2 a = c.reach b := (reverse_face (S := WW) 2 a).trans h
  have v : (reverse WW).δ 1 ((reverse WW).δ 2 a) = q := by
    rw [hb,reverse_face];exact c.reach_end b
  have l : (reverse WW).δ 0 ((reverse WW).δ 2 a) = c.baseCone d := by
    rw [hb,reverse_face];exact c.reach_start b
  have hf (t) (x : (reverse (Out b y)).obj t) (i : EndpointPath.I.{u+1}.obj t) :
      p.app t (f.app t (x,i)) = route (X := reverse WW) ((reverse WW).δ 2 a) i := by
    rw [hb]; exact travel_route c (b := b) (y := y) x i
  let m : reverse (Out b y) ⟶ At (W := WW) q z :=
    inside (PathExtension.endpoint _ 0 ≫ f) (fun t x => (hf t x _).trans (route_start v))
  obtain ⟨k,H,h₀,h₁⟩ := straighten (Cylinder.out_left (X := reverse WW) z) a ha m f hf
    (fun _ _ => rfl) (stop c y) (by rw [l]; exact stop_route c y)
    (fun t x => Subtype.ext (prism_zero c (n := t.unop.len) (b := b) (y := y) x))
  refine ⟨k,H,h₁,?_⟩
  intro t x
  rw [h₀]
  exact prism_one c (n := t.unop.len) (b := b) (y := y) x

/-- The fixed-source correction works simultaneously on the entire outgoing
right space for every coherent target, including non-strict target tracks. -/
theorem fixed [SSet.Quasicategory S] (b y : ConeData d 0)
    (a : ConeData (r ≫ d) 2) (h : (WW).δ 0 a = c.reach b)
    (e : (WW).δ 1 a = (WW).σ 0 ((R).app _ b)) :
    ∃ (k : 𝟙_ SSet ⟶ Out ((R).app _ b) ((R).app _ y))
      (H : Out b y ⊗ 𝕀 ⟶ Out ((R).app _ b) ((R).app _ y)),
      (∀ t x, H.app t (x,Span.clock t 0) = k.app t PUnit.unit) ∧
       ∀ t x, (H.app t (x,Span.clock t 1)).val = (R).app _ x.val := by
  obtain ⟨k,H,h₁,h₀⟩ := rectified c b y a h e
  obtain ⟨w,G,g₀,g₁⟩ := turnBack (M := Out b y) (W := WW) k H h₁
  refine ⟨w,G,g₀,?_⟩
  intro t x
  rw [g₁]
  exact h₀ t x

theorem initial [SSet.Quasicategory S] (v : EndCap (𝟙 L)) (b : ConeData d 0)
    (a : ConeData d 2) (h : (under d).δ 0 a = v.reach b)
    (e : (under d).δ 1 a = (under d).σ 0 b) : IsColimitVertex d b := by
  refine ⟨Assembly.under_quasi d,fun y => ?_⟩
  obtain ⟨k,H,h₀,h₁⟩ := fixed v b y a h e
  refine ⟨k,H,?_,?_⟩ <;> apply NatTrans.ext <;> funext t x
  · exact h₀ t x
  exact Subtype.ext (h₁ t x)

end GLCFoundations.FilteredField.Fixed
