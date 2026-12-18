import GLCUnionFlagAppend
import GLCUnionFlagGateMap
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

variable {F A}
def clip (s : Finset J) (z : Token F A t) : Token F A t :=
  ⟨_,trim s z.d,z.i,z.u,(mask F A s).app t z.x,z.h.cap s⟩

def add (s : Finset J) (z : Token F A t) (a : I.obj t) : Token F A t :=
  ⟨_,cap s z.d,old z.i,gate z.u a,(mask F A s).app t z.x,by rw [cap_old];exact z.h.cap s⟩

theorem clip_rel (s : Finset J) {z w : Token F A t} (e : Rel z w) : Rel (clip s z) (clip s w) := by
  cases e with
  | change d g j u x h => exact .change (trim s d) g j u _ (h.cap s)
  | pre d a u x h => exact .pre (trim s d) a u _ (h.cap s)

theorem add_rel (s : Finset J) (a : I.obj t) {z w : Token F A t} (e : Rel z w) :
    gen (add s z a) = gen (add s w a) := by
  cases e with
  | change d g j u x h => exact change_of (Right.extend g) (cap_res s d g) (act_old g j) (gate_send g u a)
  | @pre p d i' i b u x h =>
    simp only [add,gate_pre]
    exact Quot.sound (Rel.pre (cap s d) (i' := old i') (i := old i) (before b) (gate u a) _ (by rw [cap_old];exact h.cap s))

variable (F A)
def projectTo (s : Finset J) : bar F A ⟶ bar F A where
  app _ := Quot.map (clip s) (fun _ _ h => clip_rel s h)
  naturality := by
    intro t r f
    funext x
    obtain ⟨z,rfl⟩ := gen_surj x
    exact congrArg gen (show clip s (z.pull f) = (clip s z).pull f from
      tok_eq rfl rfl (congrFun ((mask F A s).naturality f) z.x))

def append (s : Finset J) : bar F A ⊗ I ⟶ bar F A where
  app _ b := Quot.lift (fun z => gen (add s z b.2)) (fun _ _ e => add_rel s b.2 e) b.1
  naturality := by
    intro t r f
    funext b
    obtain ⟨x,a⟩ := b
    obtain ⟨z,rfl⟩ := gen_surj x
    exact congrArg gen (show add s (z.pull f) (I.map f a) = (add s z a).pull f from
      tok_eq rfl rfl (congrFun ((mask F A s).naturality f) z.x))

end Resolution
end GLCFoundations.Spaces.Subsets
