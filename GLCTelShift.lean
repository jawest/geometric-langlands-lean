import GLCTelLinear

/-! The chain telescope and the data of a cocone on consecutive arrows in each parameter degree. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
open CochainComplex HomologicalComplex

abbrev family (F : ℕ → Ch k) (j : ULift.{u} ℕ) := F j.down
abbrev sum (F : ℕ → Ch k) := total (family F)
abbrev inc (F : ℕ → Ch k) (j : ℕ) : F j ⟶ sum F := inj (family F) (ULift.up j)

def advance : sum F ⟶ sum F :=
  Sigma.desc (f := family F) (fun j => f j.down ≫ inc F (j.down+1))

def diff : sum F ⟶ sum F := 𝟙 _ - advance f
abbrev telescope := mappingCone (diff f)
abbrev legMap (j : ℕ) : F j ⟶ telescope f := inc F j ≫ mappingCone.inr (diff f)

theorem step (j : ℕ) : inc F j ≫ advance f = f j ≫ inc F (j+1) := by
  rw [advance,inc,inj,Sigma.ι_desc]

theorem restrict_diff (j : ℕ) (x : (sHom (sum F) Y).obj t) :
    (pre (inc F j) Y).app t ((pre (diff f) Y).app t x) =
    minus ((pre (inc F j) Y).app t x)
      ((pre (f j) Y).app t ((pre (inc F (j+1)) Y).app t x)) := by
  change SignedSpan.res k Y (inc F j) t (SignedSpan.res k Y (diff f) t (show el _ _ t from x)) = _
  rw [← SignedSpan.res_comp,diff,Preadditive.comp_sub,Category.comp_id,step,
    SignedSpan.res_sub,SignedSpan.res_comp]
  rfl

@[ext] structure Train (a : (ambient k) _⦋n⦌) where
  car : ∀ j, Panel a (f j)
  seam : ∀ j, (car j).col = (car (j+1)).diag

@[ext] structure Pairing (a : (ambient k) _⦋n⦌) (d : X ⟶ Y) where
  l : Panel a d
  r : Panel a (0 : X ⟶ (0 : Ch k))
  common : l.diag = r.diag

variable {f} {d : X ⟶ Y}

def Train.pull (b : Train f a) (θ : ⦋m⦌ ⟶ ⦋n⦌) : Train f ((ambient k).map θ.op a) where
  car j := (b.car j).pull θ
  seam j := by rw [Panel.pull_col,Panel.pull_diag,b.seam]

def Pairing.pull (b : Pairing a d) (θ : ⦋m⦌ ⟶ ⦋n⦌) : Pairing ((ambient k).map θ.op a) d where
  l := b.l.pull θ
  r := b.r.pull θ
  common := by rw [Panel.pull_diag,Panel.pull_diag,b.common]

def Pairing.joined (b : Pairing a d) : (ConeTrack.spanUnder k d) _⦋n⦌ :=
  ⟨b.l.val,b.r.val,b.l.front,b.r.front,congrArg Cell.val b.common⟩

def decode (x : (ConeTrack.spanUnder k d) _⦋n⦌) :
    Pairing ((ambient k).map (tailBlock n).op x.left) d :=
  ⟨⟨x.left,x.front,rfl⟩,⟨x.right,x.other,(Under.same_tail x).symm⟩,Cell.ext x.shared⟩

theorem diag_eq {d : X ⟶ Y} (w : Panel a d) (x : Cell a X)
    (h : ∀ i t (b : (link i).obj t), (w.film.run i).app t (start b) = (x.read.run i).app t b) :
    w.diag = x := by
  apply Cell.injective
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t b
  exact (w.initial b).symm.trans (h i t b)

end GLCFoundations.FieldStages.Weights.Telescope
