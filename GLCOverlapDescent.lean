import GLCOverlapUnion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right ( tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open SpaceBridge (Out)
variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex} {m : (A : SSet) ⟶ Out b y}
  {α : P ⟶ Right.space b.tip y.tip}

open Chart (drop)

/-- The overlap cylinder is required only on the intersection. -/
def Fits (u : Chart m α) (W : K.Subcomplex)
    (q : ConeData (W.ι ≫ d) 0) (e : ConeData (W.ι ≫ d) 1) : Prop :=
  ∃ N : P ⟶ Out q (seen W y), Match (drop d u.dom W) e A (m ≫ cut W b y) (u.old W) N

/-- Local-to-global criterion. A partial extension only needs one
strictly enlarging chart with a compatible overlap, even at limit stages. -/
theorem assemble [SSet.Quasicategory S] (r : A.ι ≫ α = m ≫ Maps.act (target d) b y)
    (grow : ∀ u : Chart m α, u.dom ≠ ⊤ →
      ∃ (W : K.Subcomplex) (q : ConeData (W.ι ≫ d) 0) (e : ConeData (W.ι ≫ d) 1),
        ¬ W ≤ u.dom ∧ (under _).δ 1 e = q ∧ (under _).δ 0 e = seen W b ∧ Fits u W q e) :
    Solved (target d) A m α := by
  obtain ⟨u,hu⟩ := Chart.maximal r
  apply u.finish
  by_contra h
  obtain ⟨W,q,e,f,s,l,c⟩ := grow u h
  obtain ⟨v,j,k⟩ := (u.neighbor_iff W (q := q) (e := e) s l).mpr c
  obtain ⟨z,i,a,_⟩ := Chart.merge r k
  exact f (j ▸ a.1.trans (hu z i).1)

def onPart {T : SSet.{u+1}} (p : S ⟶ T) (d : K ⟶ S) (W : K.Subcomplex) :
    under (W.ι ≫ d) ⟶ under (W.ι ≫ d ≫ p) := Spaces.push p _

theorem part_end {T : SSet.{u+1}} (p : S ⟶ T) (d : K ⟶ S) (W : K.Subcomplex)
    (b : ConeData d 0) :
    (onPart p d W).app _ (seen W b) = seen W (Spaces.applyCone p b) := rfl

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Windows (Bounds part)
open Spaces (applyCone)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {g : shape J ⟶ ambient k}
  {B : Ch k} {w : ConeData g 0}

abbrev mapped (B : Ch k) (w : ConeData g 0) := applyCone (Spaces.toSpaces B) w

/-- A sufficient descent condition. The partial family stays over one
fixed apex extension. The new window uses a field-colimit source. -/
def Descent (B : Ch k) (w : ConeData g 0)
    (y : ConeData (g ≫ Spaces.toSpaces B) 0) {A : P.Subcomplex}
    (m : (A : SSet) ⟶ Out (mapped B w) y) : Prop :=
  ∃ α : P ⟶ Right.space (mapped B w).tip y.tip,
    A.ι ≫ α = m ≫ Maps.act (target _) (mapped B w) y ∧
    ∀ u : Chart m α, u.dom ≠ ⊤ →
      ∃ (i : Bounds J) (q : ConeData (Probe.piece g i) 0) (e : ConeData (Probe.piece g i) 1),
        ¬ part i ≤ u.dom ∧ IsColimitVertex (Probe.piece g i) q ∧
        (under _).δ 1 e = q ∧ (under _).δ 0 e = seen (part i) w ∧
        Fits u (part i) ((onPart (Spaces.toSpaces B) g (part i)).app _ q) ((onPart (Spaces.toSpaces B) g (part i)).app _ e)

theorem extend_family {z : ConeData (g ≫ Spaces.toSpaces B) 0}
    {f : (A : SSet) ⟶ Out (mapped B w) z} (h : Descent B w z f) :
    ∃ H : P ⟶ Out (mapped B w) z, A.ι ≫ H = f := by
  letI := Spaces.quasicategory.{u}
  obtain ⟨α,r,l⟩ := h
  suffices Solved (target (g ≫ Spaces.toSpaces B)) A f α by
    obtain ⟨H,i,_⟩ := this
    exact ⟨H,i⟩
  refine assemble r ?_
  intro u h
  obtain ⟨i,q,e,hq,_,s,t,c⟩ := l u h
  let p := onPart (Spaces.toSpaces B) g (part i)
  refine ⟨part i,(onPart (Spaces.toSpaces B) g (part i)).app _ q,(onPart (Spaces.toSpaces B) g (part i)).app _ e,hq,?_,?_,c⟩
  · exact (congrFun (p.naturality (SimplexCategory.δ 1).op) e).symm.trans (congrArg (p.app _) s)
  exact (congrFun (p.naturality (SimplexCategory.δ 0).op) e).symm.trans
    ((congrArg (p.app _) t).trans (part_end _ _ _ _))

end GLCFoundations.FilteredField.Overlap
