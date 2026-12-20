import GLCCommaFinalDecode
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.CommaFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly FilteredField
open CoherentNerve.Span (reverse clock turn)
open EndpointPath (I hold)
open PathExtension (endpoint)
open DirectFinal (Good contracted)
open Windows (Bounds part)
variable {J C D : Type u} [SmallCategory J] [SmallCategory C] [SmallCategory D]
  {S E : SSet.{u+1}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

open Bridge
variable (F : C ⥤ D)

def leg : ∀ x : Bridge F, low (obj F x) ⟶ x
  | low d => 𝟙 d
  | high c => 𝟙 (F.obj c)

theorem natural {x y : Bridge F} (f : x ⟶ y) :
    (lower F).map ((project F).map f) ≫ leg F y = leg F x ≫ f := by
  cases x <;> cases y
  · exact (comp_id _).trans (id_comp _).symm
  · exact (comp_id _).trans (id_comp _).symm
  · exact PEmpty.elim f
  exact (comp_id _).trans (id_comp _).symm

def state (x : Bridge F) : Fin 2 → Bridge F
  | 0 => low (obj F x)
  | 1 => x

def step {x y : Bridge F} (f : x ⟶ y) :
    ∀ (i j : Fin 2), i ≤ j → (state F x i ⟶ state F y j)
  | 0, 0, _ => (lower F).map ((project F).map f)
  | 0, 1, _ => leg F x ≫ f
  | 1, 1, _ => f
  | 1, 0, h => False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)

theorem step_id (x : Bridge F) (i : Fin 2) :
    step F (𝟙 x) i i le_rfl = 𝟙 _ := by
  fin_cases i
  · exact ((project F) ⋙ (lower F)).map_id _
  rfl

theorem step_comp {x y z : Bridge F} (f : x ⟶ y) (g : y ⟶ z)
    (i j k : Fin 2) (a : i ≤ j) (b : j ≤ k) :
    step F (f ≫ g) i k (a.trans b) = step F f i j a ≫ step F g j k b := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) a) |
      exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) b) | rfl |
      exact ((project F) ⋙ (lower F)).map_comp f g | exact (assoc (leg F x) f g).symm | skip
  change leg F x ≫ f ≫ g = (lower F).map ((project F).map f) ≫ leg F y ≫ g
  rw [← assoc ((lower F).map _),natural,assoc]

def delay (x : ComposableArrows (Bridge F) n) (a : I.{u+1} _⦋n⦌) :
    ComposableArrows (Bridge F) n where
  obj i := state F (x.obj i) (a.down.toOrderHom i)
  map f := step F (x.map f) _ _ (a.down.toOrderHom.monotone (leOfHom f))
  map_id i := by rw [x.map_id,step_id]
  map_comp f g := by
    rw [x.map_comp]
    exact step_comp F _ _ _ _ _ _ _

def slide : shape (Bridge F) ⊗ I ⟶ shape (Bridge F) where
  app t z := ULift.up (delay F (n:=t.unop.len) z.1.down z.2)
  naturality _ _ _ := rfl

abbrev proj := act (project F)
abbrev base := act (lower F)

theorem start : endpoint _ 0 ≫ slide F = proj F ≫ base F := rfl
theorem finish : endpoint _ 1 ≫ slide F = 𝟙 _ := rfl

theorem fixed : slide F ≫ proj F = hold _ ≫ proj F := by
  apply NatTrans.ext
  funext t z
  apply ULift.ext
  let x := z.1.down
  let i := z.2.down.toOrderHom
  have v (b : Bridge F) (a : Fin 2) : obj F (state F b a) = obj F b := by fin_cases a <;> rfl
  refine CategoryTheory.Functor.ext (fun j => v (x.obj j) (i j)) ?_
  intro j k f
  suffices ∀ a b (e : a ≤ b), (project F).map (step F (x.map f) a b e) =
      eqToHom (v (x.obj j) a) ≫ (project F).map (x.map f) ≫ eqToHom (v (x.obj k) b).symm from
    this (i j) (i k) (i.monotone (leOfHom f))
  intro a b e
  fin_cases a <;> fin_cases b <;> first | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) e) |
    rw [show v _ _ = rfl from rfl,eqToHom_refl,id_comp,show v _ _ = rfl from rfl,eqToHom_refl,comp_id]
  · rfl
  · change (project F).map (leg F (x.obj j) ≫ x.map f) = _
    rw [Functor.map_comp]
    have unit (b : Bridge F) : (project F).map (leg F b) = 𝟙 _ := by cases b <;> rfl
    rw [unit,id_comp]
  rfl

end GLCFoundations.CommaFinal
