import GLCLegsTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Viable
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open Legs (OnBoundary)


/-- Every intersection with a directed union is captured in one stage.
The ambient complex and the union may be arbitrarily large. -/
def Testable (W : K.Subcomplex) : Prop :=
  ∀ {ι : Type (u+1)} [Nonempty ι] (F : ι → K.Subcomplex), Directed (· ≤ ·) F →
    ∀ U : K.Subcomplex, (∀ t (z : K.obj t), z ∈ U.obj t → ∃ i, z ∈ (F i).obj t) →
      ∃ i, U ⊓ W ≤ F i

theorem Testable.sup {U W : K.Subcomplex} (h : Testable U) (g : Testable W) :
    Testable (U ⊔ W) := by
  intro ι _ F d V e
  obtain ⟨i,a⟩ := h F d V e
  obtain ⟨j,b⟩ := g F d V e
  obtain ⟨k,l,r⟩ := d i j
  exact ⟨k,fun t _ z => z.2.elim (fun m => l t (a t ⟨z.1,m⟩))
    (fun m => r t (b t ⟨z.1,m⟩))⟩

def generated (x : K _⦋n⦌) : K.Subcomplex where
  obj t z := ∃ f : t.unop ⟶ ⦋n⦌, K.map f.op x = z
  map φ _ h := by
    obtain ⟨f,rfl⟩ := h
    exact ⟨φ.unop ≫ f,by rw [op_comp,FunctorToTypes.map_comp_apply]; rfl⟩

theorem contains (x : K _⦋n⦌) : x ∈ (generated x).obj _ :=
  ⟨𝟙 _, by rw [op_id,FunctorToTypes.map_id_apply]⟩

theorem generated_le {x : K _⦋n⦌} {W : K.Subcomplex} (h : x ∈ W.obj _) :
    generated x ≤ W := by
  rintro _ _ ⟨f,rfl⟩
  exact W.map _ h

/-- It suffices to check the bounded list of maps from ordinals of
size at most that of x, even when x has repeated or identified faces. -/
theorem transfers (x : K _⦋n⦌) (U V : K.Subcomplex)
    (h : ∀ (i : Fin (n+1)) (f : ⦋i.val⦌ ⟶ ⦋n⦌),
      K.map f.op x ∈ U.obj _ → K.map f.op x ∈ V.obj _) (m : ℕ)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (l : K.map f.op x ∈ U.obj _) : K.map f.op x ∈ V.obj _ := by
  induction m with
  | zero => exact h 0 _ l
  | succ m ih =>
    by_cases e : Function.Injective f.toOrderHom
    · have z := Fintype.card_le_of_injective _ e
      simp only [Fintype.card_fin] at z
      exact h ⟨m+1,z⟩ _ l
    obtain ⟨i,g,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f e
    have q := U.map (SimplexCategory.δ i.castSucc).op l
    change K.map (SimplexCategory.δ i.castSucc).op (K.map (SimplexCategory.σ i ≫ g).op x) ∈ U.obj _ at q
    rw [← FunctorToTypes.map_comp_apply,← op_comp,← Category.assoc,
      SimplexCategory.δ_comp_σ_self,id_comp] at q
    rw [op_comp,FunctorToTypes.map_comp_apply]
    exact V.map _ (ih _ q)

abbrev Faces (n : ℕ) := Σ i : Fin (n+1), (⦋i.val⦌ ⟶ ⦋n⦌)

instance finiteFaces : Finite (Faces n) := by
  letI (i : Fin (n+1)) : Finite (⦋i.val⦌ ⟶ ⦋n⦌) :=
    Finite.of_injective (fun f : ⦋i.val⦌ ⟶ ⦋n⦌ => (f.toOrderHom : Fin (i.val+1) → Fin (n+1)))
      (fun f g e => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e))
  unfold Faces
  infer_instance

theorem testable (x : K _⦋n⦌) : Testable (generated x) := by
  intro ι _ F d U e
  have bound (s : Finset (Faces n)) :
      ∃ i, ∀ j ∈ s, K.map j.2.op x ∈ U.obj _ → K.map j.2.op x ∈ (F i).obj _ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι,fun j h => by simp at h⟩
    | @insert a s _ ih =>
      obtain ⟨i,hi⟩ := ih
      have ex : ∃ k, K.map a.2.op x ∈ U.obj _ → K.map a.2.op x ∈ (F k).obj _ := by
        by_cases l : K.map a.2.op x ∈ U.obj _
        · obtain ⟨k,hk⟩ := e _ _ l
          exact ⟨k,fun _ => hk⟩
        exact ⟨i,fun h => False.elim (l h)⟩
      obtain ⟨k,hk⟩ := ex
      obtain ⟨r,p,q⟩ := d i k
      refine ⟨r,?_⟩
      intro j hj l
      rcases Finset.mem_insert.mp hj with rfl|w
      · exact q _ (hk l)
      exact p _ (hi j w l)
  letI := Fintype.ofFinite (Faces n)
  obtain ⟨i,hi⟩ := bound Finset.univ
  refine ⟨i,?_⟩
  rintro t z ⟨l,f,rfl⟩
  exact transfers x U (F i) (fun j g => hi ⟨j,g⟩ (Finset.mem_univ _)) t.unop.len f l

end GLCFoundations.FilteredField.Viable
