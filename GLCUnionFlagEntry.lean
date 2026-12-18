import GLCUnionFlagPort
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

theorem row_eq {c e : Data (stages F A) n} (a : c = e) {p : (link i).obj t}
    (h : atPt c.tip i = atPt e.tip i) :
    (castTo _ h).app t ((row c i).app t p) = (row e i).app t p := by subst e; rfl

theorem data_ext {c e : Data (stages F A) n} (a : c.tip = e.tip)
    (h : ∀ i t (p : (link i).obj t), (castTo _ (congrArg (fun x => atPt x i) a)).app t
      ((row c i).app t p) = (row e i).app t p) : c = e := by
  have aux {x y : nerve.{u} _⦋n⦌} (l : Grid (stages F A) x) (r : Grid (stages F A) y)
      (a : x = y) (h : ∀ i t (p : (link i).obj t), (castTo _ (congrArg (fun x => atPt x i) a)).app t
      ((rows l i).app t p) = (rows r i).app t p) : Subsets.build l = Subsets.build r := by
    subst y
    apply congrArg Subsets.build
    apply Grid.ext
    funext i
    apply collect_inj
    apply NatTrans.ext
    funext t p
    exact h i t p
  exact (build_view c).symm.trans ((aux _ _ a h).trans (build_view e))

theorem uncast {B C : Kan.{u}} (l : B = Z) (r : C = Z) (e : B = C)
    (x : (maps X B.val).obj t) (y : (maps X C.val).obj t)
    (h : (castTo X l).app t x = (castTo X r).app t y) : (castTo X e).app t x = y := by
  subst B C
  exact h

theorem track_nat (c : Data (stages F A) 0) (θ : t ⟶ r) :
    (maps (bar F A) (apex c).val).map θ (track c t) = track c r := by
  rw [track,nat,single ((link (first 0)).map θ (direct t))]

abbrev Out (b d : Data (stages F A) 0) := Cylinder.Mapped (X := under (diagram (stages F A))) b d

@[ext] structure Display (b d : Data (stages F A) 0) (n : ℕ) where
  x : ∀ i : V.{u} n, link i ⟶ sHom (apex b) (apex d)
  sq : ∀ i : V.{u} n, link i ⊗ I ⟶ maps (bar F A) (apex d).val
  low : ∀ i t (p : (link i).obj t), (sq i).app t (p,clock t 0) = track d t
  high : ∀ i t (p : (link i).obj t), (sq i).app t (p,clock t 1) =
      (Times _ _ _).app t (track b t,(x i).app t p)
  join : ∀ {i j : V.{u} n} {t} (p : (link i).obj t) (c : (paths (bump i) (bump j)).obj t),
    (x j).app t (Right.join p c) = (x i).app t p
  trim : ∀ {i j : V.{u} n} {t} (p : (link i).obj t) (c : (paths (bump i) (bump j)).obj t)
    (s : I.obj t), (sq j).app t (Right.join p c,s) = (sq i).app t (p,s)

end Resolution
end GLCFoundations.Spaces.Subsets
