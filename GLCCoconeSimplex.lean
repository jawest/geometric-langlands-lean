import GLCCoconeGlue

/-! # A simplex diagram has a single mixed simplex in each parameter degree -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

def free (S : SSet.{u}) (p : ℕ) : SSet.{u} where
  obj t := S.obj (op (block p t.unop.len))
  map θ := S.map (both (𝟙 ⦋p⦌) (arr θ.unop)).op
  map_id t := by
    change S.map (both (𝟙 ⦋p⦌) (𝟙 ⦋t.unop.len⦌)).op = _
    rw [both_id,op_id,CategoryTheory.Functor.map_id]
  map_comp {i j k} θ ψ := by
    change S.map (both (𝟙 ⦋p⦌) (arr ψ.unop ≫ arr θ.unop)).op = _
    rw [← Functor.map_comp,← op_comp,both_comp,Category.id_comp]

variable {d : Δ[p] ⟶ S}

def read (x : ConeData d n) : S.obj (op (block p n)) := SSet.yonedaEquiv (X := mixed S n) x.cells

theorem read_base (x : ConeData d n) :
    S.map (front p n).op (read x) = SSet.yonedaEquiv d := by
  exact (SSet.yonedaEquiv_comp x.cells (diagram S n)).symm.trans
    (congrArg SSet.yonedaEquiv x.base)

theorem read_tip (x : ConeData d n) : S.map (back p n).op (read x) = x.tip :=
  (SSet.yonedaEquiv_comp x.cells (apex S n)).symm.trans (congrArg SSet.yonedaEquiv x.tail)

theorem read_inj : Function.Injective (read (d := d) (n := n)) := by
  intro x y h
  apply ConeData.ext
  · rw [← read_tip,← read_tip,h]
  exact SSet.yonedaEquiv.injective h

theorem read_pull (x : ConeData d n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    read (x.pull f) = S.map (both (𝟙 ⦋p⦌) f).op (read x) :=
  SSet.yonedaEquiv_comp x.cells (reindex S f)

def evaluate (d : Δ[p] ⟶ S) : under d ⟶ free S p where
  app _ x := read x
  naturality _ _ θ := by funext x; exact read_pull x (arr θ.unop)

def pack (d : Δ[p] ⟶ S) (x : S.obj (op (block p n)))
    (h : S.map (front p n).op x = SSet.yonedaEquiv d) : ConeData d n where
  tip := S.map (back p n).op x
  cells := SSet.yonedaEquiv.symm x
  base := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact h
  tail := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    rfl

theorem read_pack (d : Δ[p] ⟶ S) (x : S.obj (op (block p n))) (h) :
    read (pack d x h) = x := (SSet.yonedaEquiv (X := mixed S n) (n := ⦋p⦌)).apply_symm_apply x

theorem both_zero (f : ⦋m⦌ ⟶ ⦋n⦌) :
    both (𝟙 ⦋0⦌) f = Span.shift f := by
  ext i : 3
  rcases blocks (p := 0) (n := m) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · have e : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst i
    exact (both_front _ _ _).trans (by simp [val,front,Span.shift])
  exact (both_back _ _ i).trans (by
    change val (back 0 n) (val f i) = val (Span.shift f) (val (back 0 m) i)
    have e {l} (j : Idx l) : val (back 0 l) j = j.succ := Fin.ext (Nat.add_comm 1 _)
    rw [e,e];simp [val,Span.shift])

theorem both_succ (p : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    both (𝟙 ⦋p+1⦌) f = Span.shift (both (𝟙 ⦋p⦌) f) := by
  have e {l} (j : Idx l) :
      val (back (p+1) l) j = (val (back p l) j).succ := Fin.ext (by
    change p+1+1+j.val = p+1+j.val+1; omega)
  have g (x : Idx (m+p+1)) : val (Span.shift (both (𝟙 ⦋p⦌) f)) x.succ =
      (val (both (𝟙 ⦋p⦌) f) x).succ := by simp [val,Span.shift]
  ext i : 3
  change val (both (𝟙 ⦋p+1⦌) f) i = val (Span.shift (both (𝟙 ⦋p⦌) f)) i
  rcases blocks (p := p+1) (n := m) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front]
    induction i using Fin.cases with
    | zero => simp [val,front,Span.shift]
    | succ i =>
      exact ((g (val (front p m) i)).trans (congrArg Fin.succ (both_front _ _ i))).symm
  rw [both_back,e,e,g,both_back]

theorem free_quasi (S : SSet.{u}) [SSet.Quasicategory S] (p : ℕ) : SSet.Quasicategory (free S p) := by
  induction p generalizing S with
  | zero =>
    have e : free S 0 = Span.Under.D S := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro i j θ
      simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
      exact congrArg (fun a => S.map a.op) (both_zero (arr θ.unop))
    rw [e]
    exact Span.Under.InnerLift.source (Span.Under.drop_lift S)
  | succ p ih =>
    have e : free S (p+1) = free (Span.Under.D S) p := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro i j θ
      simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
      exact congrArg (fun a => S.map a.op) (both_succ p (arr θ.unop))
    rw [e]
    letI := Span.Under.InnerLift.source (Span.Under.drop_lift S)
    exact ih _

theorem simplex_quasi (d : Δ[p] ⟶ S) [SSet.Quasicategory S] : SSet.Quasicategory (under d) := by
  letI := free_quasi S p
  apply SSet.quasicategory_of_filler
  intro n i a h₀ hn
  let w := Span.Under.Fan.read a
  obtain ⟨x,hx⟩ := (w.map (evaluate d)).fill h₀ hn
  have h : S.map (front p (n+2)).op x = SSet.yonedaEquiv d := by
    have e := read_base (w.face 0 h₀.ne)
    rw [show read (w.face 0 h₀.ne) = S.map (both (𝟙 ⦋p⦌) (SimplexCategory.δ 0)).op x
      from (hx 0 h₀.ne).symm,← FunctorToTypes.map_comp_apply,← op_comp,front_both,Category.id_comp] at e
    exact e
  refine ⟨pack d (n := n+2) x h,fun j hj => read_inj (d := d) (n := n+1) ?_⟩
  change read ((pack d x h).pull (SimplexCategory.δ j)) = _
  rw [read_pull,read_pack]
  exact hx j hj

end GLCFoundations.CoherentNerve.Cocones
