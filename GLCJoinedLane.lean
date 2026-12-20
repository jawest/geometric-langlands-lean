import GLCJoinedLift
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
universe u
namespace GLCFoundations.Spaces.Resolution
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open EndpointPath (I)
open PathExtension (endpoint)
open LiftWindow (Walk Shade rail Marked Box vertical tone time ordered forgetShade prolong)
open CommaFinal (act)
open Cylinder (Witness)
open SpaceBridge (coneOf)
open FieldStages.Weights.Telescope.Idem
variable {J : Type u} [PartialOrder J] {D E : J ⥤ Kan.{u}}
  {t : SimplexCategoryᵒᵖ} {n : ℕ}

/-- Two ordered copies and a common apex. -/
structure Lane (J : Type u) where
  key : WithTop J
  side : Fin 2

instance (J : Type u) [PartialOrder J] : Preorder (Lane J) :=
  Preorder.lift fun x => (x.key,x.side)

def level (b : Fin 2) : J ⥤ Lane J where
  obj i := ⟨i,b⟩
  map f := homOfLE (show (WithTop.some _ : WithTop J) ≤ WithTop.some _ ∧ b ≤ b from
    ⟨WithTop.coe_le_coe.mpr (leOfHom f),le_rfl⟩)

def orderedWord (x : ComposableArrows (WithTop J) n) (b : ⦋n⦌ ⟶ ⦋1⦌) :
    ComposableArrows (Lane J) n where
  obj i := ⟨x.obj i,val b i⟩
  map f := homOfLE ⟨leOfHom (x.map f),b.toOrderHom.monotone (leOfHom f)⟩

def embed : Lane J ⥤ Walk (WithTop J) where
  obj z := (z.key,.mark z.side)
  map f := (homOfLE (show _ ≤ _ ∧ _ ≤ _ from leOfHom f).1,PUnit.unit)
  map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

def prism (G : Lane J ⥤ Kan.{u}) : Box (WithTop J) ⟶ nerve.{u} where
  app t x := strict (orderedWord (n:=t.unop.len) x.1.down x.2.down ⋙ G)
  naturality := by
    intro t s θ
    funext x
    exact (SpaceBridge.reindex (orderedWord (n:=t.unop.len) x.1.down x.2.down ⋙ G)
      (Right.arr θ.unop)).symm

theorem keep_order (G : Lane J ⥤ Kan.{u}) (h : Marked (J:=WithTop J) (S:=nerve.{u}) (prism G)) :
    ∃ d : shape (Walk (WithTop J)) ⟶ nerve.{u},
      act embed ≫ d = SpaceBridge.diagram G := by
  letI := quasicategory.{u}
  obtain ⟨d,_,e⟩ := prolong (J:=WithTop J) (S:=nerve.{u}) (H:=prism G) h
  refine ⟨d,?_⟩
  apply NatTrans.ext
  funext t x
  let z := (act embed).app t x
  have w : z ∈ (ordered (WithTop J)).obj t := by
    intro i j l
    exact (show _ ≤ _ ∧ _ ≤ _ from leOfHom (x.down.map (homOfLE l))).2
  refine (e _ _ w).trans ?_
  apply congrArg (@strict Kan.{u} _ _ t.unop.len)
  exact congrArg (· ⋙ G) (show orderedWord (n:=t.unop.len)
    ((forgetShade (WithTop J)).app _ z).down (time z w) = x.down from
    ComposableArrows.ext (fun _ => rfl) (fun _ _ => Subsingleton.elim _ _))

def rise (i : WithTop J) : (⟨i,0⟩ : Lane J) ⟶ ⟨i,1⟩ :=
  homOfLE ⟨le_rfl,by exact (by decide : (0 : Fin 2) ≤ 1)⟩

theorem prism_edge (G : Lane J ⥤ Kan.{u}) (i : WithTop J) :
    (prism G).app _ (vertical i 1) = edge (G.map (rise i)) := by
  apply congrArg (@strict Kan.{u} _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
  exact congrArg G.map (Subsingleton.elim _ _)

variable (a : D ⟶ E) (c : Cocone E)
def node (D : J ⥤ Kan.{u}) (c : Cocone E) : WithTop J → Fin 2 → Kan.{u}
  | none, _ => c.pt
  | some i, b => if b = 0 then D.obj i else E.obj i

def connect : ∀ {x y : WithTop J} {b d : Fin 2}, x ≤ y → b ≤ d → (node D c x b ⟶ node D c y d)
  | none, none, _, _, _, _ => 𝟙 _
  | none, some _, _, _, e, _ => False.elim (not_le_of_gt (WithTop.coe_lt_top _) e)
  | some i, none, b, _, _, _ =>
    if hb : b = 0 then eqToHom (if_pos hb) ≫ a.app i ≫ c.ι.app i
    else eqToHom (if_neg hb) ≫ c.ι.app i
  | some i, some _, b, d, l, e =>
    let f := homOfLE (WithTop.coe_le_coe.mp l)
    if hb : b = 0 then
      eqToHom (if_pos hb) ≫
        (if hd : d = 0 then D.map f ≫ eqToHom (if_pos hd).symm
         else a.app i ≫ E.map f ≫ eqToHom (if_neg hd).symm)
    else
      eqToHom (if_neg hb) ≫ E.map f ≫
        eqToHom (if_neg (fun hd => hb (le_antisymm (e.trans hd.le) (Fin.zero_le _)))).symm

theorem two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> decide

def linked (c : Cocone E) (a : D ⟶ E) : Lane J ⥤ Kan.{u} where
  obj x := node D c x.key x.side
  map f := connect a c (leOfHom f).1 (leOfHom f).2
  map_id x := by
    rcases x with ⟨x,i⟩
    cases x using WithTop.recTopCoe <;> rcases two i with rfl|rfl <;>
      simp only [node,connect,dite_true,ite_true,dif_pos rfl,if_pos rfl,if_neg (by decide : (1 : Fin 2) ≠ 0),dif_neg (by decide : (1 : Fin 2) ≠ 0),
        eqToHom_refl,id_comp,comp_id,show ∀ i : J, homOfLE (le_refl i) = 𝟙 _ from
          fun i => Subsingleton.elim _ _,D.map_id,E.map_id]
  map_comp {x y z} f g := by
    have law {x y z : WithTop J} {i j k : Fin 2} (p : i ≤ j) (q : j ≤ k) (l : x ≤ y) (r : y ≤ z) :
        connect a c (l.trans r) (p.trans q) = connect a c l p ≫ connect a c r q := by
      cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;> cases z using WithTop.recTopCoe <;> first
        | exact False.elim (not_le_of_gt (WithTop.coe_lt_top _) l)
        | exact False.elim (not_le_of_gt (WithTop.coe_lt_top _) r)
        | skip
      all_goals rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;> rcases two k with rfl|rfl <;> first
        | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) p)
        | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) q)
        | simp only [node,connect,dite_true,ite_true,dif_pos rfl,if_pos rfl,if_neg (by decide : (1 : Fin 2) ≠ 0),dif_neg (by decide : (1 : Fin 2) ≠ 0),
            eqToHom_refl,id_comp,comp_id,assoc,c.w,← D.map_comp,← E.map_comp,
            a.naturality_assoc,a.naturality]
      all_goals rfl
    exact law (leOfHom f).2 (leOfHom g).2 (leOfHom f).1 (leOfHom g).1

end GLCFoundations.Spaces.Resolution
