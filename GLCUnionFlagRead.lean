import GLCUnionFlagEvaluate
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

def feed (F : J → Ch k) (A : Ch k) (d : Word J p) (i : V.{u} p)
    (x : (FiniteSupport.atStage F A (d.obj i.down)).obj t) (v : (Right.leg i).obj t) :
    (bar F A).obj t :=
  gen ⟨p,d,i,v,(enter F A _).app t x,here _ x⟩

theorem feed_pre (d : Word J p) (a : (paths i' i).obj t) (v : (Right.leg i).obj t)
    (x : (FiniteSupport.atStage F A (d.obj i'.down)).obj t) :
    feed F A d i' x (Right.join (before a) v) =
      feed F A d i ((up F A (climb d a)).app t x) v := by
  refine (Quot.sound (Rel.pre d a v _ (here _ x))).trans ?_
  exact congrArg gen (tok_eq rfl rfl
    (congrFun (NatTrans.congr_app (FiniteSupport.step F A (homOfLE (climb d a))) t) x).symm)

def injectAt (F : J → Ch k) (A : Ch k) (P : SSet.{u}) (d : Word J p) (i : V.{u} p) :
    (atD (stages F A) d i).val ⊗ (Right.leg i ⊗ P) ⟶ bar F A ⊗ P where
  app _ z := (feed F A d i z.1 z.2.1,z.2.2)
  naturality := by
    intro t r f
    funext z
    exact Prod.ext (congrArg gen (tok_eq rfl rfl
      (congrFun ((enter F A (d.obj i.down)).naturality f) z.1))) rfl

def decode (g : bar F A ⊗ P ⟶ Z.val) : Tracks (stages F A) Z P where
  run d i := curry (injectAt F A P d i ≫ g)
  prepend := by
    intro p d i i' t a u v
    apply test
    intro r f x
    change (Spaces.eval _ Z.val).app r (x,(sHom (atD (stages F A) d i') Z).map f _) =
      (Spaces.eval _ Z.val).app r (x,(sHom (atD (stages F A) d i') Z).map f _)
    rw [nat,nat,nat,ev_curry,Bridge.pre,ev_rest,ev_curry]
    exact congrArg (fun w => g.app r (w,P.map f v))
      (feed_pre d ((paths i' i).map f a) ((Right.leg i).map f u) x)
  pull := by
    intro p q d θ i t u v
    apply test
    intro r f x
    rw [nat,nat,ev_curry,ev_curry]
    change g.app r (feed F A (res d θ) i x ((Right.leg i).map f u),P.map f v) =
      g.app r (feed F A d (act θ i) x ((Right.leg (act θ i)).map f (send θ u)),P.map f v)
    rw [send_nat]
    exact congrArg (fun w => g.app r (w,P.map f v))
      (Quot.sound (Rel.change d θ i ((Right.leg i).map f u) _ (here _ x)))

end Resolution
end GLCFoundations.Spaces.Subsets
