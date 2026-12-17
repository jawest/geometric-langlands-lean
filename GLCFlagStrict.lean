import GLCFlagFamilies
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
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

open FieldStages (leg)
open PerfectNerve (Good)
variable {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)

open CategoryTheory.Category
def into : Cocone (stages F A) where
  pt := union F A
  ι := {
    app := FiniteSupport.enter F A
    naturality := fun _ _ f => (FiniteSupport.step F A f).trans
      (comp_id (FiniteSupport.enter F A _)).symm }

def total : Cocone (stages F A) where
  pt := whole F A
  ι := {
    app := FiniteSupport.put F A
    naturality := fun _ _ f => (FiniteSupport.up_put F A (leOfHom f)).trans
      (comp_id (FiniteSupport.put F A _)).symm }

theorem pre_twice {U : Kan.{u}} (f : U ⟶ X) (g : X ⟶ Y) :
    Bridge.pre (f ≫ g) Z = Bridge.pre g Z ≫ Bridge.pre f Z :=
  NatTrans.congr_app (MonoidalClosed.pre_map (show U.val ⟶ X.val from f)
    (show X.val ⟶ Y.val from g)) Z.val

def restrictMaps (c : Cocone D) (w : P ⟶ sHom c.pt Y) : Tracks D Y P where
  run d i := ChosenFiniteProducts.snd _ _ ≫ w ≫ Bridge.pre (c.ι.app (d.obj i.down)) Y
  pull := by intros; rfl
  prepend := by
    intro p d i i' t x u v
    let f := d.map (homOfLE (show i'.down ≤ i.down from SimplicialThickening.Path.le
      (J := V p) (i := i') (j := i) (x.obj 0)))
    have h := congrArg (fun g => Bridge.pre g Y) (c.w f)
    dsimp only at h
    rw [pre_twice] at h
    exact congrFun (NatTrans.congr_app h.symm t) (w.app t v)

theorem flat (c : Cocone D) (w : P ⟶ sHom c.pt Y) : (restrictMaps c w).Flat :=
  by unfold Tracks.Flat; intros; rfl

theorem sample_restrict (c : Cocone D) (w : P ⟶ sHom c.pt Y) (s : Finset J) :
    (restrictMaps c w).sample s = w ≫ Bridge.pre (c.ι.app s) Y := rfl

theorem flat_ext {w z : Tracks D Y P} (h : w.Flat) (k : z.Flat)
    (e : ∀ s, w.sample s = z.sample s) : w = z := by
  apply Tracks.ext
  funext p d i
  apply NatTrans.ext
  funext t x
  obtain ⟨u,v⟩ := x
  rw [Tracks.constant_value w h,Tracks.constant_value z k,e]

end GLCFoundations.Spaces.Subsets
