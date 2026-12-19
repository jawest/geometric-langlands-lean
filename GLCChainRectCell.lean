import GLCChainRectFaces
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

/-- A face in the nerve of the ordinary ordinal, with strictly
increasing vertex labels. -/
structure Cell (n : ℕ) where
  y : naturals.{0} _⦋n⦌
  inc : StrictMono y.down.obj

namespace Cell
variable (c : Cell n)

abbrev support := nodes c.y

theorem cover (x : Word.{0} t) (h : nodes x ⊆ c.support) :
    ∃ θ : t.unop ⟶ ⦋n⦌, naturals.map θ.op c.y = x := by
  choose r hr using fun i => (mem_nodes c.y _).mp (h ((mem_nodes x _).mpr ⟨i,rfl⟩))
  have m : Monotone r := by
    intro i j hij
    apply c.inc.le_iff_le.mp
    rw [hr,hr]
    exact leOfHom (x.down.map (homOfLE hij))
  refine ⟨SimplexCategory.Hom.mk ⟨r,m⟩,ULift.ext _ _ ?_⟩
  exact ComposableArrows.ext hr (fun _ _ => Subsingleton.elim _ _)

theorem unique {θ ψ : t.unop ⟶ ⦋n⦌} (e : naturals.map θ.op c.y = naturals.map ψ.op c.y) :
    θ = ψ := by
  ext i : 3
  exact c.inc.injective (congrArg (fun z : Word t => z.down.obj i) e)

def read (z : S _⦋n⦌) (x : Word t) (h : nodes x ⊆ c.support) :=
  S.map (c.cover x h).choose.op z

theorem value (z : S _⦋n⦌) {x : Word t} (h : nodes x ⊆ c.support)
    (θ : t.unop ⟶ ⦋n⦌) (e : naturals.map θ.op c.y = x) :
    c.read z x h = S.map θ.op z :=
  congrArg (fun f : t.unop ⟶ ⦋n⦌ => S.map f.op z)
    (c.unique (t:=t) ((c.cover x h).choose_spec.trans e.symm))

def diagram (z : S _⦋n⦌) : Family S where
  dom U := U ⊆ c.support
  down a b := b.trans a
  val x h := c.read z x h
  nat l x h := by
    obtain ⟨θ,e⟩ := c.cover x h
    have q : naturals.map (l.unop ≫ θ).op c.y = naturals.map l x := by
      rw [op_comp,FunctorToTypes.map_comp_apply,e]; rfl
    rw [c.value z _ _ q,c.value z h _ e,op_comp,FunctorToTypes.map_comp_apply]
    rfl

theorem recover (z : S _⦋n⦌) : (c.diagram z).val c.y (Finset.Subset.refl _) = z := by
  change c.read z c.y (Finset.Subset.refl _) = _
  rw [c.value z (Finset.Subset.refl _) (𝟙 ⦋n⦌) (by rw [op_id,FunctorToTypes.map_id_apply]),
    op_id,FunctorToTypes.map_id_apply]

/-- Agreement on a maximal overlap simplex determines every operator. -/
theorem common {F G : Family S} (a : F.dom c.support) (b : G.dom c.support)
    (e : F.val c.y a = G.val c.y b) (x : Word t) (h : nodes x ⊆ c.support) :
    F.val x (F.down a h) = G.val x (G.down b h) := by
  obtain ⟨θ,rfl⟩ := c.cover x h
  exact (F.nat θ.op _ a).trans ((congrArg (S.map θ.op) e).trans (G.nat θ.op _ b).symm)

end Cell

end GLCFoundations.ChainRect
