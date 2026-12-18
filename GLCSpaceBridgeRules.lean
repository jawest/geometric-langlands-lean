import GLCSpaceBridgeCompress
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

variable {K L : SSet.{u}} {F : J ⥤ SSet.{u}} {z : Cocone F}
abbrev Cell (K : SSet.{u}) := Σ n, K.nonDegenerate n
abbrev Family (K L : SSet.{u}) := ∀ i : Cell K, L _⦋i.1⦌

abbrev Rule (K : SSet.{u}) := Σ i j : Cell K, Σ r : Fin (i.1+j.1+1),
  {v : (⦋r.val⦌ ⟶ ⦋i.1⦌) × (⦋r.val⦌ ⟶ ⦋j.1⦌) //
    K.map v.1.op i.2.val = K.map v.2.op j.2.val}

theorem finite_rules (h : Finite (Cell K)) : Finite (Rule K) := by
  haveI (a b : ℕ) : Finite (⦋a⦌ ⟶ ⦋b⦌) := by
    apply Finite.of_injective (fun f : ⦋a⦌ ⟶ ⦋b⦌ => (f.toOrderHom : Fin (a+1) → Fin (b+1)))
    exact fun f g e => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e)
  unfold Rule
  infer_instance

def Respects (w : Family K L) (r : Rule K) : Prop :=
  L.map r.2.2.2.val.1.op (w r.1) = L.map r.2.2.2.val.2.op (w r.2.1)

theorem consistent (w : Family K L) (h : ∀ r, Respects w r) (i j : Cell K)
    (f : t.unop ⟶ ⦋i.1⦌) (g : t.unop ⟶ ⦋j.1⦌)
    (e : K.map f.op i.2.val = K.map g.op j.2.val) :
    L.map f.op (w i) = L.map g.op (w j) := by
  obtain ⟨l,b,r,s,a,c⟩ := compress (p := t.unop.len) f g
  have d : K.map (r ≫ f).op i.2.val = K.map (r ≫ g).op j.2.val := by
    rw [op_comp,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply,e]
  have z : L.map (r ≫ f).op (w i) = L.map (r ≫ g).op (w j) :=
    h ⟨i,j,⟨l,Nat.lt_succ_of_le b⟩,⟨(r ≫ f,r ≫ g),d⟩⟩
  calc
    _ = L.map (s ≫ r ≫ f).op (w i) := by rw [a]
    _ = L.map (s ≫ r ≫ g).op (w j) := by simp only [op_comp,FunctorToTypes.map_comp_apply] at z ⊢;rw [z]
    _ = _ := by rw [c]

theorem glue (w : Family K L) (h : ∀ r, Respects w r) :
    ∃ e : K ⟶ L, ∀ i : Cell K, e.app _ i.2.val = w i := by
  have rep (t : SimplexCategoryᵒᵖ) (x : K.obj t) :
      ∃ i : Cell K, ∃ f : t.unop ⟶ ⦋i.1⦌, K.map f.op i.2.val = x := by
    obtain ⟨m,f,_,y,rfl⟩ := K.exists_nonDegenerate (n := t.unop.len) x
    exact ⟨⟨m,y⟩,f,rfl⟩
  choose i f a using rep
  refine ⟨{ app := fun t x => L.map (f t x).op (w (i t x))
            naturality := ?_ },?_⟩
  · intro t s g
    funext x
    change L.map (f s _).op _ = L.map g (L.map (f t x).op _)
    rw [← FunctorToTypes.map_comp_apply]
    apply consistent w h (t := s) _ _ _ (g.unop ≫ f t x)
    rw [op_comp,FunctorToTypes.map_comp_apply,a,a];rfl
  intro j
  refine (consistent w h (t := op ⦋j.1⦌) _ j _ (𝟙 _) ?_).trans ?_
  · rw [a,op_id,FunctorToTypes.map_id_apply]
  rw [op_id,FunctorToTypes.map_id_apply]

end GLCFoundations.FilteredField.SpaceBridge
