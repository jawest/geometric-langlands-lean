import GLCRightComparison

/-!
# The vertex fiber of the cocone category of a span

Glue two copies of Δ[1] ⋆ Δ[n] along the common Δ[0] ⋆ Δ[n].
The fixed edges are the first two vertices of each copy and the entire
last Δ[n] is constant at T. We also use the simplicial opposite of
this fiber, so the target block has the indexing of right path flags.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span
open Corner Right
variable {n m l : ℕ}

def turn (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun x => (θ.toOrderHom x.rev).rev,
    fun _ _ h => Fin.rev_le_rev.mpr (θ.toOrderHom.monotone (Fin.rev_le_rev.mpr h))⟩

theorem turn_comp (θ : ⦋m⦌ ⟶ ⦋n⦌) (ψ : ⦋n⦌ ⟶ ⦋l⦌) :
    turn (θ ≫ ψ) = turn θ ≫ turn ψ := by
  ext x : 3
  simp [turn]

theorem turn_id (n : ℕ) : turn (𝟙 ⦋n⦌) = 𝟙 _ := by
  ext x : 3
  exact Fin.rev_rev _

theorem turn_turn (θ : ⦋m⦌ ⟶ ⦋n⦌) : turn (turn θ) = θ := by
  ext x : 3
  simp [turn]

def shift (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m+1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cons 0 (fun x => (θ.toOrderHom x).succ), by
    intro a b
    induction a using Fin.cases <;> induction b using Fin.cases <;> simp
    exact fun h => θ.toOrderHom.monotone h⟩

theorem shift_id (n : ℕ) : shift (𝟙 ⦋n⦌) = 𝟙 _ := by
  ext x : 3
  induction x using Fin.cases <;> simp [shift]

theorem shift_comp (θ : ⦋m⦌ ⟶ ⦋n⦌) (ψ : ⦋n⦌ ⟶ ⦋l⦌) :
    shift (θ ≫ ψ) = shift θ ≫ shift ψ := by
  ext x : 3
  induction x using Fin.cases <;> simp [shift]

def base (n : ℕ) : ⦋1⦌ ⟶ ⦋n+2⦌ :=
  SimplexCategory.Hom.mk ⟨fun x => ⟨x.val,by have h : x.val < 2 := x.isLt; change x.val < n+2+1; omega⟩, fun _ _ h => h⟩

def tailBlock (n : ℕ) : ⦋n⦌ ⟶ ⦋n+2⦌ :=
  SimplexCategory.Hom.mk ⟨fun x => x.succ.succ, fun _ _ h => by simpa using h⟩

def seam (n : ℕ) : ⦋n+1⦌ ⟶ ⦋n+2⦌ :=
  shift (SimplexCategory.Hom.mk ⟨Fin.succ,fun _ _ h => by simpa using h⟩ : ⦋n⦌ ⟶ ⦋n+1⦌)

theorem base_shift (θ : ⦋m⦌ ⟶ ⦋n⦌) : base m ≫ shift (shift θ) = base n := by
  ext x : 3
  fin_cases x <;> rfl

theorem tail_shift (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    tailBlock m ≫ shift (shift θ) = θ ≫ tailBlock n := by
  ext x : 3
  simp [tailBlock,shift]

theorem seam_shift (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    seam m ≫ shift (shift θ) = shift θ ≫ seam n := by
  ext x : 3
  induction x using Fin.cases <;> simp [seam,shift]

variable {S : SSet.{u}} (f g : S _⦋1⦌) (T : S _⦋0⦌)

@[ext] structure Wing (f : S _⦋1⦌) (T : S _⦋0⦌) (n : ℕ) where
  val : S _⦋n+2⦌
  front : S.map (base n).op val = f
  back : S.map (tailBlock n).op val = S.map (SimplexCategory.const _ ⦋0⦌ 0).op T

@[ext] structure Pair (f g : S _⦋1⦌) (T : S _⦋0⦌) (n : ℕ) where
  left : Wing f T n
  right : Wing g T n
  shared : S.map (seam n).op left.val = S.map (seam n).op right.val

variable {f g T}

def Wing.pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Wing f T n) : Wing f T m where
  val := S.map (shift (shift θ)).op x.val
  front := by rw [← FunctorToTypes.map_comp_apply, ← op_comp, base_shift, x.front]
  back := by
    rw [← FunctorToTypes.map_comp_apply, ← op_comp, tail_shift, op_comp,
      FunctorToTypes.map_comp_apply, x.back, ← FunctorToTypes.map_comp_apply, ← op_comp]
    rfl

def Pair.pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Pair f g T n) : Pair f g T m where
  left := x.left.pull θ
  right := x.right.pull θ
  shared := by
    simp only [Wing.pull, ← FunctorToTypes.map_comp_apply, ← op_comp, seam_shift]
    rw [op_comp, FunctorToTypes.map_comp_apply, x.shared,
      FunctorToTypes.map_comp_apply]

def cocones (f g : S _⦋1⦌) (T : S _⦋0⦌) : SSet.{u} where
  obj t := Pair f g T t.unop.len
  map θ := Pair.pull (arr θ.unop)
  map_id t := by
    funext x
    change Pair.pull (𝟙 ⦋t.unop.len⦌) x = x
    apply Pair.ext <;> apply Wing.ext <;>
      simp only [Pair.pull, Wing.pull, shift_id, op_id, FunctorToTypes.map_id_apply]
  map_comp θ ψ := by
    funext x
    change Pair.pull (arr ψ.unop ≫ arr θ.unop) x = Pair.pull (arr ψ.unop) (Pair.pull (arr θ.unop) x)
    apply Pair.ext <;> apply Wing.ext <;>
      simp only [Pair.pull, Wing.pull, shift_comp, op_comp, FunctorToTypes.map_comp_apply]

def reverse (S : SSet.{u}) : SSet.{u} where
  obj t := S.obj t
  map θ := S.map (turn (arr θ.unop)).op
  map_id t := by
    change S.map (turn (𝟙 ⦋t.unop.len⦌)).op = _
    rw [turn_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {i j k} θ ψ := by
    change S.map (turn (arr ψ.unop ≫ arr θ.unop)).op = _
    rw [turn_comp, op_comp, CategoryTheory.Functor.map_comp]

abbrev fiber (f g : S _⦋1⦌) (T : S _⦋0⦌) := reverse (cocones f g T)

theorem base_zero : base 0 = SimplexCategory.δ 2 := by ext x : 3; fin_cases x <;> rfl
theorem seam_zero : seam 0 = SimplexCategory.δ 1 := by ext x : 3; fin_cases x <;> rfl

end GLCFoundations.CoherentNerve.Span
