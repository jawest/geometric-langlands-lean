import GLCCubeFlags
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Kan extension over a cube with one lower face missing

Attach one embedded simplex at a time. The intersection at each
attachment is an ordinary horn. A maximal extendible domain exists
because the set of supports is finite, even though the cube has
simplices in arbitrarily high dimensions.
-/

open CategoryTheory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cube

section Attach
variable {X Y : SSet.{u}} {n : ℕ}

/-- Glue a Kan filler on a simplex to a map already defined on A,
assuming the simplex meets A in exactly the indicated horn. -/
theorem attach [SSet.KanComplex Y] (A B : X.Subcomplex) (le : A ≤ B)
    (i : Fin (n+2)) (σ : Δ[n+1] ⟶ X) (inj : ∀ m, Function.Injective (σ.app m))
    (overlap : ∀ m x, σ.app m x ∈ A.obj m ↔ x ∈ Λ[n+1,i].obj m)
    (cover : ∀ m, ∀ x ∈ B.obj m, x ∈ A.obj m ∨ ∃ y, σ.app m y = x)
    (f : (A : SSet) ⟶ Y) :
    ∃ g : (B : SSet) ⟶ Y, ∀ m (x : A.obj m), g.app m ⟨x,le m x.property⟩ = f.app m x := by
  let h : (Λ[n+1,i] : SSet) ⟶ (A : SSet) :=
    { app := fun m x => ⟨σ.app m x.val, (overlap m x.val).mpr x.property⟩
      naturality := by
        intro m l θ
        funext x
        exact Subtype.ext (congrFun (σ.naturality θ) x.val) }
  obtain ⟨b, hb⟩ := SSet.KanComplex.hornFilling (h ≫ f)
  have aux (m) (x : B.obj m) (hn : x.val ∉ A.obj m) : ∃ y, σ.app m y = x.val :=
    (cover _ _ x.property).resolve_left hn
  let g (m) (x : B.obj m) : Y.obj m :=
    if hx : x.val ∈ A.obj m then f.app m ⟨x,hx⟩ else b.app m (aux m x hx).choose
  have old (m) (x : B.obj m) (hx : x.val ∈ A.obj m) :
      g m x = f.app m ⟨x,hx⟩ := dif_pos hx
  have cell (m) (x : B.obj m) (y) (hy : σ.app m y = x.val) : g m x = b.app m y := by
    obtain ⟨x,hx⟩ := x
    change σ.app m y = x at hy
    subst x
    unfold g
    split
    next ha =>
      exact congrFun (NatTrans.congr_app hb m) ⟨y,(overlap m y).mp ha⟩
    next ha =>
      exact congrArg (b.app m) (inj m (aux _ ⟨_,hx⟩ ha).choose_spec)
  refine ⟨{ app := g, naturality := ?_ }, fun m x => old _ _ x.property⟩
  intro m l θ
  funext x
  let z : B.obj l := (B : SSet).map θ x
  change g l z = Y.map θ (g m x)
  rcases cover _ _ x.property with hx|⟨y,hy⟩
  · rw [old _ _ hx, old _ z (A.map θ hx)]
    exact congrFun (f.naturality θ) ⟨_,hx⟩
  · have hz : σ.app l ((Δ[n+1] : SSet).map θ y) = z.val :=
      (congrFun (σ.naturality θ) y).trans (congrArg (X.map θ) hy)
    rw [cell _ _ _ hy, cell _ _ _ hz]
    exact congrFun (b.naturality θ) y

end Attach

/-- The cube on I. In each degree a simplex is a monotone flag of subsets. -/
abbrev cube (I : Type u) : SSet.{u} where
  obj m := Fin (m.unop.len + 1) →o Set I
  map θ x := x.comp θ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {I : Type u} {k : I} {D : Set (Set (Set I))} {A : Set (Set I)} {p : Set I}

abbrev support {m : SimplexCategoryᵒᵖ} (x : (cube I).obj m) : Set (Set I) :=
  Set.range (fun j => x j)

def sub (d : Domain k D) : (cube I).Subcomplex where
  obj _ := {x | support x ∈ D}
  map θ x hx := d.down (B := support x) (fun _ ⟨j, he⟩ => ⟨θ.unop.toOrderHom j, he⟩) hx

/-- The subcomplex consisting of all faces except the lower k-face. -/
abbrev corner (k : I) := sub (sides_domain k)

variable {n : ℕ}

def simplex (e : Fin (n+2) ↪o Set I) : Δ[n+1] ⟶ cube I where
  app _ x := e.toOrderHom.comp (SSet.stdSimplex.objEquiv x).toOrderHom
  naturality _ _ _ := rfl

theorem simplex_injective (e : Fin (n+2) ↪o Set I) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((simplex e).app m) := by
  intro x y h
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  exact e.injective (congrArg (fun z : (cube I).obj m => z i) h)

theorem simplex_range (e : Fin (n+2) ↪o Set I) {m : SimplexCategoryᵒᵖ}
    (x : (cube I).obj m) (h : support x ⊆ Set.range e) :
    ∃ y, (simplex e).app m y = x := by
  have hr (j : Fin (m.unop.len + 1)) : ∃ i, e i = x j := h ⟨j,rfl⟩
  choose f hf using hr
  let θ : m.unop ⟶ ⦋n+1⦌ := SimplexCategory.Hom.mk {
    toFun := f
    monotone' := by
      intro i j hij
      rw [← e.le_iff_le, hf, hf]
      exact x.monotone hij }
  exact ⟨SSet.stdSimplex.objEquiv.symm θ, OrderHom.ext _ _ (funext hf)⟩

/-- Inside the simplex numbered by e, the old domain pulls back to
the horn opposite the newly inserted vertex. -/
theorem Step.intersection (st : Step k D A p) (d : Domain k D)
    (e : Fin (n+2) ↪o Set I) (he : Set.range e = insert (insert k p) A)
    (i : Fin (n+2)) (hi : e i = insert k p)
    (m : SimplexCategoryᵒᵖ) (x : (Δ[n+1] : SSet.{u}).obj m) :
    (simplex e).app m x ∈ (sub d).obj m ↔ x ∈ Λ[n+1,i].obj m := by
  let θ := (SSet.stdSimplex.objEquiv x).toOrderHom
  have hs : support ((simplex e).app m x) ⊆ insert (insert k p) A := by
    rw [← he]
    rintro _ ⟨j,rfl⟩
    exact ⟨θ j,rfl⟩
  refine (st.overlap _ hs).trans ?_
  change (¬ A ⊆ Set.range (fun l => e (θ l))) ↔ Set.range θ ∪ {i} ≠ Set.univ
  apply not_congr
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h j
    have hj : e j ∈ insert (insert k p) A := he ▸ Set.mem_range_self j
    rcases hj with hq|ha
    · exact Or.inr (e.injective (hq.trans hi.symm))
    · obtain ⟨l,hl⟩ := h ha
      exact Or.inl ⟨l,e.injective hl⟩
  · intro h v hv
    obtain ⟨j,rfl⟩ := show v ∈ Set.range e by rw [he]; exact Or.inr hv
    rcases h j with ⟨l,hl⟩|hj
    · exact ⟨l,congrArg e hl⟩
    · exact (st.fresh ((congrArg e (show j = i from hj)).trans hi ▸ hv)).elim

variable {Y : SSet.{u}} [SSet.KanComplex Y]

theorem Step.extend [Finite I] (st : Step k D A p) (d : Domain k D)
    (f : ((sub d) : SSet) ⟶ Y) :
    ∃ g : ((sub (st.grow d)) : SSet) ⟶ Y, ∀ m (x : (sub d).obj m),
      g.app m ⟨x,Or.inl x.property⟩ = f.app m x := by
  have hn : p ≠ insert k p := fun e => st.last.2.1 (e.symm ▸ Set.mem_insert k p)
  obtain ⟨n,e,he⟩ := enumerate st.flag (Or.inr st.last.1) (Set.mem_insert _ _) hn
  obtain ⟨i,hi⟩ := show insert k p ∈ Set.range e by rw [he]; exact Set.mem_insert _ _
  refine attach (sub d) (sub (st.grow d)) (fun _ _ hx => Or.inl hx) i (simplex e)
    (simplex_injective e) (st.intersection d e he i hi) ?_ f
  intro m x hx
  rcases hx with h|h
  · exact Or.inl h
  · exact Or.inr (simplex_range e x (by rw [he]; exact h))

/-- Every map from the union of all cube faces except the lower k-face
extends to the cube in a Kan complex. The coordinate type is any finite type. -/
theorem extend [Finite I] (k : I) (f : (corner k : SSet) ⟶ Y) :
    ∃ g : cube I ⟶ Y, (corner k).ι ≫ g = f := by
  let L := {D : Set (Set (Set I)) | ∃ (d : Domain k D) (a : (sub d : SSet) ⟶ Y),
    ∀ m (x : (corner k).obj m), a.app m ⟨x,d.base x.property⟩ = f.app m x}
  have hl : L.Nonempty := ⟨sides k,sides_domain k,f,fun _ _ => rfl⟩
  obtain ⟨D,⟨d,a,ha⟩,hm⟩ := Set.Finite.exists_maximal_wrt id L (Set.toFinite L) hl
  have all (m) (x : (cube I).obj m) : support x ∈ D := by
    by_contra hx
    have hf : Flag (support x) := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact (le_total i j).imp (fun h => x.monotone h) (fun h => x.monotone h)
    obtain ⟨A,p,st⟩ := next_step d ⟨_,hf,hx⟩
    obtain ⟨b,hb⟩ := st.extend d a
    let E := adjoin D (insert (insert k p) A)
    have he : E ∈ L := ⟨st.grow d,b,fun l z => (hb l ⟨z,d.base z.property⟩).trans (ha l z)⟩
    have eq : D = E := hm E he (fun _ h => Or.inl h)
    have hA : A ∈ D := eq.symm ▸ (show A ∈ E from Or.inr (Set.subset_insert _ _))
    exact (st.overlap A (Set.subset_insert _ _)).mp hA Set.Subset.rfl
  let lift : cube I ⟶ (sub d : SSet) :=
    { app := fun m x => ⟨x,all m x⟩
      naturality := by intros; funext x; exact Subtype.ext rfl }
  refine ⟨lift ≫ a, ?_⟩
  apply NatTrans.ext
  funext m x
  exact ha m x


/-- Projection onto a single interval factor. -/
def coordinate (k : I) : cube I ⟶ Δ[1] where
  app _ z := SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk {
    toFun l := if k ∈ z l then 1 else 0
    monotone' := by
      intro l m hlm
      dsimp only
      split
      next h => rw [if_pos (z.monotone hlm h)]
      next => exact Fin.zero_le _ })
  naturality _ _ _ := rfl

/-- The diagonal from the empty set to the complement of k. -/
def diagonal (k : I) : (cube I) _⦋1⦌ where
  toFun i := {j | i = 1 ∧ j ≠ k}
  monotone' := by
    intro i j h l hl
    exact ⟨le_antisymm (Fin.le_last j) (hl.1 ▸ h),hl.2⟩

theorem diagonal_mem_iff (k r : I) :
    diagonal k ∈ (corner r).obj (op ⦋1⦌) ↔ k ≠ r := by
  constructor
  · rintro (⟨i,h⟩|⟨i,hi,h⟩)
    · exact (show False from (by decide : (0 : Fin 2) ≠ 1) (h _ ⟨0,rfl⟩).1).elim
    · have he : i = k := Classical.byContradiction fun hn => h _ ⟨1,rfl⟩ ⟨rfl,hn⟩
      exact he ▸ hi
  · intro h
    refine .inr ⟨k,h,?_⟩
    rintro _ ⟨l,rfl⟩ ha
    exact ha.2 rfl

theorem diagonal_coordinate {k r : I} (h : k ≠ r) :
    (coordinate r).app (op ⦋1⦌) (diagonal k) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  apply SSet.stdSimplex.objEquiv.injective
  ext l : 3
  change (if r ∈ diagonal k l then (1 : Fin 2) else 0) = l
  have he : r ∈ diagonal k l ↔ l = 1 := ⟨And.left,fun hl => ⟨hl,h.symm⟩⟩
  simp only [he]
  fin_cases l <;> decide

end GLCFoundations.Cube
