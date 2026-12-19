import GLCMatchingSweep
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Matching
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (arr extend)
open FiniteSubcomplex.Envelope
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Windows (Bounds part)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {c : EndCap (𝟙 K)} {f : L ⟶ K}

/-- The swept subcomplex can move during the contraction. -/
structure Preserved (c : EndCap (𝟙 K)) (f : L ⟶ K) : Prop where
  tip : ∃ l, f.app _ l = c.top
  stays : ∀ {n : ℕ} (x : L _⦋n⦌), ∃ y, f.app _ y = c.add (f.app _ x)

abbrev old (f : L ⟶ K) := Subpresheaf.range (Cones.revMap f)

theorem inside (h : Preserved c f) (t) (x : (old f).obj t) (i : EndpointPath.I.{u+1}.obj t) :
    ∃ y : L.obj t, f.app t y = (sweep c).app t (x.val,i) := by
  obtain ⟨_,z,rfl⟩ := x
  obtain ⟨a,e⟩ := h.stays (n := t.unop.len) z
  let θ := select (arr (Cylinder.revTime.{u+1,u+1} i).down)
  exact ⟨L.map θ.op a,(FunctorToTypes.naturality _ _ f θ.op a).trans (congrArg (K.map θ.op) e)⟩

variable [Mono f]
theorem inj (f : L ⟶ K) [Mono f] (t) : Function.Injective (f.app t) :=
  (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).mp inferInstance t)

def track (h : Preserved c f) : (old f : SSet) ⊗ 𝕀 ⟶ reverse L where
  app t x := (inside h t x.1 x.2).choose
  naturality := by
    intro t s θ
    funext x
    apply inj f s
    refine (inside h s _ _).choose_spec.trans ?_
    have e := congrFun ((sweep c).naturality θ) (x.1.val,x.2)
    refine e.trans ?_
    exact ((congrFun ((Cones.revMap f).naturality θ) (inside h t x.1 x.2).choose).trans
      (congrArg ((reverse K).map θ) (inside h t x.1 x.2).choose_spec)).symm

/-- Relative lift for right fibrations. On the reversed cylinder, pull the
old section back along the moving subcomplex for the entire homotopy. -/
theorem sections (h : Preserved c f) {p : X ⟶ K} (hp : AfterFirst p)
    (a : L ⟶ X) (e : a ≫ p = f) :
    ∃ b : K ⟶ X, f ≫ b = a ∧ b ≫ p = 𝟙 _ := by
  obtain ⟨l,hl⟩ := h.tip
  let r := Assembly.constant K l
  let m := Cones.revMap (r ≫ a)
  have hm (t) (z : K.obj t) : p.app t (m.app t z) = (sweep c).app t (z,clock t 0) :=
    (congrFun (NatTrans.congr_app e t) (r.app t z)).trans
      ((Assembly.point_map f l t).trans ((congrArg (fun v => Cylinder.point (X := K) v t) hl).trans
        (first c t z).symm))
  have edge (t) (x : (old f).obj t) (i : EndpointPath.I.{u+1}.obj t) :
      f.app t ((track h).app t (x,i)) = (sweep c).app t (x.val,i) :=
    (inside h t x i).choose_spec
  obtain ⟨H,u,_,w⟩ := Cylinder.lift (Assembly.left_of_before (flip hp)) (old f) (sweep c) m
    (track h ≫ Cones.revMap a) hm
    (fun t x i => (congrFun (NatTrans.congr_app e t) _).trans (edge t x i))
    (fun t x => congrArg (a.app t) (inj f t ((edge t x _).trans
      ((hm t x.val).symm.trans (congrFun (NatTrans.congr_app e t) (r.app t x.val))))))
  let b := (Reflection.unreverse K).inv ≫ Cones.revMap (PathExtension.endpoint _ 1 ≫ H) ≫
    (Reflection.unreverse X).hom
  refine ⟨b,?_,?_⟩
  · apply NatTrans.ext
    funext t z
    let x : (old f).obj t := ⟨_,z,rfl⟩
    exact (w t x (clock _ 1)).trans (congrArg (a.app t)
      (inj f t ((edge t x _).trans (last c t x.val))))
  apply NatTrans.ext
  funext t z
  exact (congrFun (NatTrans.congr_app u t) (z,clock _ 1)).trans (last c t z)

end GLCFoundations.FilteredField.Matching
