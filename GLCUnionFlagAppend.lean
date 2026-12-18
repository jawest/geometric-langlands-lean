import GLCUnionFlagGate
import GLCUnionFlagToken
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

variable (s : Finset J)
def trim (d : Word J p) : Word J p where
  obj i := d.obj i ⊓ s
  map f := homOfLE (inf_le_inf (leOfHom (d.map f)) le_rfl)

def cap (d : Word J p) : Word J (p+1) where
  obj := Fin.lastCases s (fun i => d.obj i ⊓ s)
  map {i j} f := homOfLE (by
    have e : i ≤ j := leOfHom f
    clear f
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
    · exact le_rfl
    · exact (not_le_of_gt (Fin.castSucc_lt_last _) e).elim
    · exact inf_le_right
    exact inf_le_inf (leOfHom (d.map (homOfLE (Fin.castSucc_le_castSucc_iff.mp e)))) le_rfl)

theorem cap_old (d : Word J p) (i : V.{u} p) : (cap s d).obj (old i).down = d.obj i.down ⊓ s :=
  by simp [cap,old]

theorem cap_end (d : Word J p) : (cap s d).obj (Fin.last _) = s := by simp [cap]

theorem cap_res (d : Word J p) (f : ⦋q⦌ ⟶ ⦋p⦌) :
    cap s (res d f) = res (cap s d) (Right.extend f) := by
  apply ComposableArrows.ext _ (fun _ _ => Subsingleton.elim _ _)
  intro i
  change _ = (cap s d).obj ((Right.extend f).toOrderHom i)
  induction i using Fin.lastCases with
  | last => erw [extend_tip,cap_end,cap_end]
  | cast i =>
    rw [extend_old]
    exact (cap_old s _ (ULift.up.{u} i)).trans (cap_old s d (act f (ULift.up i))).symm

theorem cap_front (d : Word J p) : res (cap s d) (Right.initial p) = trim s d :=
  ComposableArrows.ext (fun i => cap_old s d (ULift.up.{u} i)) (fun _ _ => Subsingleton.elim _ _)

theorem cap_trim (d : Word J p) : trim s (cap s d) = cap s d := by
  apply ComposableArrows.ext _ (fun _ _ => Subsingleton.elim _ _)
  intro i
  change (cap s d).obj i ⊓ s = _
  apply inf_eq_left.mpr
  induction i using Fin.lastCases with
  | last => rw [cap_end]
  | cast i =>
    rw [cap_old s d (ULift.up.{u} i)]
    exact inf_le_right

variable {F A}
theorem change_of {d : Word J p} {e : Word J q} (f : ⦋q⦌ ⟶ ⦋p⦌) (h : e = res d f)
    (w : act f j = i) {u : (Right.leg j).obj t} {v : (Right.leg i).obj t}
    (l : ∀ r x, old x ∈ (v.obj r).I ↔ ∃ z, old z ∈ (u.obj r).I ∧ act f z = x)
    {x : (small F A).obj t} {a : In x (e.obj j.down)} {b : In x (d.obj i.down)} :
    gen ⟨q,e,j,u,x,a⟩ = gen ⟨p,d,i,v,x,b⟩ := by
  subst e i
  have r : v = send f u := by
    apply Prism.has_ext (m := t.unop.len)
    intro k z
    exact (l k.down z).trans (send_old f u k.down z).symm
  subst v
  exact Quot.sound (Rel.change d f j u x a)

end Resolution
end GLCFoundations.Spaces.Subsets
