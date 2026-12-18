import GLCUnionFlagMask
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

structure Token (t : SimplexCategoryᵒᵖ) where
  p : ℕ
  d : Word J p
  i : V.{u} p
  u : (Right.leg i).obj t
  x : (small F A).obj t
  h : In x (d.obj i.down)

variable {F A}

theorem climb (d : Word J p) (a : (paths i' i).obj t) : d.obj i'.down ≤ d.obj i.down :=
  leOfHom (d.map (homOfLE (show i'.down ≤ i.down from
    SimplicialThickening.Path.le (J := V p) (i := i') (j := i) (a.obj 0))))

inductive Rel : Token F A t → Token F A t → Prop
  | change {p q : ℕ} (d : Word J p) (f : ⦋q⦌ ⟶ ⦋p⦌) (j : V.{u} q) (u : (Right.leg j).obj t)
      (x : (small F A).obj t) (h : In x (d.obj (act f j).down)) :
    Rel ⟨q,res d f,j,u,x,h⟩ ⟨p,d,act f j,send f u,x,h⟩
  | pre {p : ℕ} (d : Word J p) {i' i : V.{u} p} (a : (paths i' i).obj t) (u : (Right.leg i).obj t)
      (x : (small F A).obj t) (h : In x (d.obj i'.down)) :
    Rel ⟨p,d,i',Right.join (before a) u,x,h⟩ ⟨p,d,i,u,x,h.mono (climb d a)⟩

theorem tok_eq {d e : Word J p} {u v : (Right.leg i).obj t} {x y : (small F A).obj t}
    {h : In x (d.obj i.down)} {k : In y (e.obj i.down)} (a : d = e) (b : u = v) (c : x = y) :
    (⟨p,d,i,u,x,h⟩ : Token F A t) = ⟨p,e,i,v,y,k⟩ := by subst e v y; rfl

theorem send_nat (f : ⦋q⦌ ⟶ ⦋p⦌) (u : (Right.leg j).obj t) (θ : t ⟶ r) :
    (Right.leg _).map θ (send f u) = send f ((Right.leg j).map θ u) :=
  (congrFun ((Right.push (act (Right.extend f)) (act_old f j) (act_end f)).naturality θ) u).symm

def Token.pull (f : t ⟶ r) (z : Token F A t) : Token F A r :=
  ⟨_,z.d,z.i,(Right.leg z.i).map f z.u,(small F A).map f z.x,z.h.map f⟩

theorem Rel.pull (f : t ⟶ r) {z b : Token F A t} (h : Rel z b) : Rel (z.pull f) (b.pull f) := by
  cases h with
  | change d g j u x h =>
    simp only [Token.pull,send_nat]
    exact .change d g j ((Right.leg j).map f u) _ (h.map f)
  | pre d a u x h =>
    exact .pre d ((paths _ _).map f a) ((Right.leg _).map f u) _ (h.map f)

def bar (F : J → Ch k) (A : Ch k) : SSet.{u} where
  obj t := Quot (Rel (F := F) (A := A) (t := t))
  map f := Quot.map (Token.pull f) (fun _ _ h => h.pull f)
  map_id t := by
    funext x
    induction x using Quot.ind with | _ z =>
    apply congrArg (Quot.mk Rel)
    obtain ⟨p,d,i,u,x,h⟩ := z
    exact tok_eq rfl (FunctorToTypes.map_id_apply _ u) (FunctorToTypes.map_id_apply _ x)
  map_comp f g := by
    funext x
    induction x using Quot.ind with | _ z =>
    apply congrArg (Quot.mk Rel)
    exact tok_eq rfl (FunctorToTypes.map_comp_apply _ f g z.u) (FunctorToTypes.map_comp_apply _ f g z.x)

abbrev gen (z : Token F A t) : (bar F A).obj t := Quot.mk Rel z

theorem gen_surj (z : (bar F A).obj t) : ∃ w : Token F A t, gen w = z := by
  induction z using Quot.ind
  exact ⟨_,rfl⟩

def project (F : J → Ch k) (A : Ch k) : bar F A ⟶ small F A where
  app _ := Quot.lift Token.x (by intro z w h;cases h <;> rfl)
  naturality _ _ _ := by funext x;induction x using Quot.ind;rfl

end Resolution
end GLCFoundations.Spaces.Subsets
