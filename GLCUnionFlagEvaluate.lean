import GLCUnionFlagEquiv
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

theorem test {x y : (maps X Y).obj t}
    (h : ∀ {r} (f : t ⟶ r) (v : X.obj r),
      (Spaces.eval X Y).app r (v,(maps X Y).map f x) =
      (Spaces.eval X Y).app r (v,(maps X Y).map f y)) : x = y := by
  apply (SSet.yonedaEquiv (X := maps X Y) (n := t.unop)).symm.injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq,MonoidalClosed.uncurry_eq]
  ext r ⟨v,f⟩ : 2
  exact h f.down.op v

theorem ev_curry (g : X ⊗ P ⟶ Y) (x : X.obj t) (p : P.obj t) :
    (Spaces.eval X Y).app t (x,(curry g).app t p) = g.app t (x,p) := by
  have h := MonoidalClosed.uncurry_curry g
  rw [MonoidalClosed.uncurry_eq] at h
  exact congrFun (NatTrans.congr_app h t) (x,p)

theorem nat {f : X ⟶ Y} (θ : t ⟶ r) (x : X.obj t) :
    Y.map θ (f.app t x) = f.app r (X.map θ x) := (congrFun (f.naturality θ) x).symm

def value (b : Tracks (stages F A) Z P) (p : P.obj t) (z : Token F A t) : Z.val.obj t :=
  (Spaces.eval _ Z.val).app t ((takeAt F A (z.d.obj z.i.down)).app t z.x.val,
    (b.run z.d z.i).app t (z.u,p))

theorem sound (b : Tracks (stages F A) Z P) (p : P.obj t) {x y : Token F A t} (h : Rel x y) :
    value b p x = value b p y := by
  cases h with
  | change d f i u x h =>
    dsimp only [value]
    rw [b.pull]; rfl
  | pre d a u x h =>
    dsimp only [value]
    rw [b.prepend]
    unfold Bridge.pre
    rw [ev_rest]
    exact congrArg (fun z => (Spaces.eval _ Z.val).app t (z,(b.run d _).app t (u,p))) (h.raise (climb d a))

def realize (b : Tracks (stages F A) Z P) : bar F A ⊗ P ⟶ Z.val where
  app _ z := Quot.lift (value b z.2) (fun _ _ => sound b z.2) z.1
  naturality := by
    intro t r f
    funext ⟨x,p⟩
    obtain ⟨z,rfl⟩ := gen_surj x
    change value b (P.map f p) (z.pull f) = Z.val.map f (value b p z)
    simp only [value,Token.pull]
    refine Eq.trans ?_ (congrFun ((Spaces.eval _ Z.val).naturality f)
      ((takeAt F A (z.d.obj z.i.down)).app t z.x.val,(b.run z.d z.i).app t (z.u,p)))
    simp only [types_comp_apply]
    apply congrArg ((Spaces.eval (FiniteSupport.atStage F A (z.d.obj z.i.down)) Z.val).app r)
    exact Prod.ext
      (congrFun ((takeAt F A (z.d.obj z.i.down)).naturality f) z.x.val)
      (congrFun ((b.run z.d z.i).naturality f) (z.u,p))

end Resolution
end GLCFoundations.Spaces.Subsets
