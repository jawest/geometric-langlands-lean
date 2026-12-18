import GLCUnionFlagRead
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
variable {J : Type u} {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}
open FiniteSupport (small put enter takeAt up)

variable {F A} {P Q X Y : SSet.{u}} {Z W : Kan.{u}}
open MonoidalClosed (curry uncurry comp)

theorem onto (y : (bar F A).obj t) : ∃ (p : ℕ) (d : Word J p) (i : V.{u} p), ∃ x v,
    feed F A d i x v = y := by
  obtain ⟨z,rfl⟩ := gen_surj y
  exact ⟨_,z.d,z.i,_,z.u,congrArg gen (tok_eq rfl rfl z.h.expand)⟩

def collect (b : Tracks (stages F A) Z P) : P ⟶ maps (bar F A) Z.val := curry (realize b)

theorem collect_at (b : Tracks (stages F A) Z P) (d : Word J p) (i : V.{u} p)
    (x : (FiniteSupport.atStage F A (d.obj i.down)).obj t) (u : (Right.leg i).obj t) (v : P.obj t) :
    (Spaces.eval _ Z.val).app t (feed F A d i x u,(collect b).app t v) =
      (Spaces.eval _ Z.val).app t (x,(b.run d i).app t (u,v)) := by
  rw [collect,ev_curry]
  exact congrArg (fun a => (Spaces.eval _ Z.val).app t (a,(b.run d i).app t (u,v)))
    (congrFun (NatTrans.congr_app (FiniteSupport.put_take F A (d.obj i.down)) t) x)

theorem collect_decode (g : P ⟶ maps (bar F A) Z.val) :
    collect (decode (Z := Z) (uncurry g)) = g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq]
  ext t ⟨x,v⟩ : 2
  obtain ⟨p,d,i,x,u,rfl⟩ := onto x
  refine (collect_at (decode (Z := Z) (uncurry g)) d i x u v).trans ?_
  dsimp only [decode]
  rw [ev_curry]
  rfl

theorem collect_inj : Function.Injective (collect (F := F) (A := A) (Z := Z) (P := P)) := by
  intro b c h
  apply Tracks.ext
  funext p d i
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq,MonoidalClosed.uncurry_eq]
  ext t ⟨x,u,v⟩ : 2
  refine (collect_at b d i x u v).symm.trans ?_
  rw [h,collect_at]
  rfl

def represent : Tracks (stages F A) Z P ≃ (P ⟶ maps (bar F A) Z.val) where
  toFun := collect
  invFun g := decode (uncurry g)
  left_inv _ := collect_inj (collect_decode _)
  right_inv g := collect_decode g

end Resolution
end GLCFoundations.Spaces.Subsets
