import GLCViableUnion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Viable
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open Legs (OnBoundary)


variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
  {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}
variable [SSet.Quasicategory S]

theorem restriction {U V : K.Subcomplex} (h : U ≤ V) :
    Cylinder.Left (shrink b y h) := by
  let f := Subpresheaf.homOfLe h
  haveI : Mono f := by
    rw [NatTrans.mono_iff_mono_app]
    intro t
    exact (mono_iff_injective _).mpr (fun _ _ e =>
      Subtype.ext (congrArg (fun z : V.obj t => z.val) e))
  have p : Lifting.BeforeLast (restrict (d := V.ι ≫ d) f rfl) := by
    intro n i hn
    exact Assembly.restrict_lifts (d := V.ι ≫ d) f rfl hn
  intro n i F G e
  have sq : CommSq F (Λ[n+1,i.castSucc]).ι (shrink b y h) G := ⟨e⟩
  haveI := Lifting.BeforeLast.right p (seen V b) (seen V y) i.castSucc
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

/-- An answer on the larger domain restricts to the desired choice
up to a single homotopy relative to the given parameter boundary. -/
def Adjust (x v : Chart a α) : Prop :=
  ∃ h : v.dom ≤ x.dom, OnBoundary A (a ≫ cut v.dom b y)
    (x.val ≫ shrink b y h) v.val

theorem exact_adjust {x v : Chart a α} (e : Adjust x v) :
    ∃ w : Chart a α, v ≤ w ∧ w.dom = x.dom := by
  obtain ⟨h,D,l,k,o⟩ := e
  obtain ⟨H,p,_,g⟩ := Cylinder.lift (restriction (b:=b) (y:=y) h) A D x.val
    (hold _ ≫ a ≫ cut x.dom b y) (fun t z => (l t z).symm) (fun t z i => (o t z i).symm)
    (fun t z => (congrFun (NatTrans.congr_app x.rel t) z).symm)
  let F := PathExtension.endpoint P 1 ≫ H
  have r : A.ι ≫ F = a ≫ cut x.dom b y := by
    apply NatTrans.ext
    funext t z
    exact g t z (clock t 1)
  have eq (t) (z : P.obj t) : (shrink b y h).app t (F.app t z) = v.val.app t z :=
    (congrFun (NatTrans.congr_app p t) (z,clock t 1)).trans (k t z)
  let w : Chart a α := {
    dom := x.dom
    val := F
    rel := r
    tipEq := fun t z => (congrArg ConeData.tip (congrArg Subtype.val (eq t z))).trans
      (v.tipEq t z) }
  refine ⟨w,⟨h,?_⟩,rfl⟩
  intro t z s a j _
  exact (congrFun (NatTrans.congr_app
    (congrArg ConeData.cells (congrArg Subtype.val (eq t z))) s) ⟨a,j⟩).symm

omit [SSet.Quasicategory S] in
theorem restrict_eq {x v : Chart a α} (h : v ≤ x) :
    x.val ≫ shrink b y h.1 = v.val := by
  apply NatTrans.ext
  funext t z
  apply Subtype.ext
  apply ConeData.ext
  · exact (x.tipEq t z).trans (v.tipEq t z).symm
  apply NatTrans.ext
  funext s a
  exact (h.2 t z s a.val a.property (h.1 s a.property)).symm

omit [SSet.Quasicategory S] in
theorem Adjust.of_le {x v : Chart a α} (h : v ≤ x) : Adjust x v :=
  ⟨h.1,hold _ ≫ v.val,fun t z => (congrFun (NatTrans.congr_app (restrict_eq h) t) z).symm,
    fun _ _ => rfl,fun t z _ => congrFun (NatTrans.congr_app v.rel t) z⟩

end GLCFoundations.FilteredField.Viable
