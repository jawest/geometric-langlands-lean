import GLCLiftWindowExtend
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)
open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] {A : Ch k}

variable {D E : J ⥤ Ch k} (a : D ⟶ E)

def obj (D E : J ⥤ Ch k) (j : J) (b : Fin 2) :=
  if b = 0 then D.obj j else E.obj j

def arrow {x y : J} (f : x ⟶ y) {b c : Fin 2} (e : b ≤ c) :
    obj D E x b ⟶ obj D E y c :=
  if hb : b = 0 then
    eqToHom (if_pos hb) ≫
      (if hc : c = 0 then D.map f ≫ eqToHom (if_pos hc).symm
       else a.app x ≫ E.map f ≫ eqToHom (if_neg hc).symm)
  else
    eqToHom (if_neg hb) ≫ E.map f ≫
      eqToHom (if_neg (fun hc => hb (le_antisymm (e.trans hc.le) (Fin.zero_le _)))).symm

theorem zero {x y : J} (f : x ⟶ y) :
    arrow a f (le_refl (0 : Fin 2)) = D.map f := by
  rw [arrow,dif_pos rfl,dif_pos rfl]
  exact (id_comp _).trans (comp_id _)

theorem one {x y : J} (f : x ⟶ y) :
    arrow a f (le_refl (1 : Fin 2)) = E.map f := by
  simp only [arrow,dif_neg (by decide : (1 : Fin 2) ≠ 0),eqToHom_refl,id_comp,comp_id]

theorem cross {x y : J} (f : x ⟶ y) :
    arrow a f (Fin.zero_le (1 : Fin 2)) = a.app x ≫ E.map f := by
  rw [arrow,dif_pos rfl,dif_neg (by decide : (1 : Fin 2) ≠ 0)]
  change 𝟙 _ ≫ a.app x ≫ E.map f ≫ 𝟙 _ = _
  rw [id_comp,comp_id]

def mix (x : ComposableArrows J n) (b : ⦋n⦌ ⟶ ⦋1⦌) :
    ComposableArrows (Ch k) n where
  obj i := obj D E (x.obj i) (val b i)
  map f := arrow a (x.map f) (b.toOrderHom.monotone (leOfHom f))
  map_id i := by
    have idLaw (y : J) (c : Fin 2) : arrow a (𝟙 y) (le_refl c) = 𝟙 _ := by
      fin_cases c
      · exact (zero a _).trans (D.map_id y)
      exact (one a _).trans (E.map_id y)
    rw [x.map_id]
    exact idLaw _ _
  map_comp {i j l} f g := by
    have law {i j l : Fin 2} (p : i ≤ j) (q : j ≤ l) {u v w : J} (r : u ⟶ v) (s : v ⟶ w) :
        arrow a (r ≫ s) (p.trans q) = arrow a r p ≫ arrow a s q := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> first
        | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) p)
        | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) q)
        | simp only [zero,one,cross,CategoryTheory.Functor.map_comp,
            ← assoc,a.naturality]
    rw [x.map_comp]
    exact law (b.toOrderHom.monotone (leOfHom f)) (b.toOrderHom.monotone (leOfHom g)) _ _

def motion : Box J ⟶ ambient k where
  app t x := CoherentNerve.strict (mix a (n:=t.unop.len) x.1.down x.2.down)
  naturality := by
    intro t s θ
    funext x
    exact (strict_map (mix a (n:=t.unop.len) x.1.down x.2.down) (Right.arr θ.unop)).symm

end GLCFoundations.LiftWindow
