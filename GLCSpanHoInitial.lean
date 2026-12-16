import GLCSpanUnderHorn
import GLCEndpointPath
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# From right mapping space contractions to ordinary initiality

An edge of the right mapping space gives a relation in the pinned
homotopy category. Inner 2-horns reduce paths to single edges. Together
these give a native IsInitial for the image of the original vertex.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open scoped ReflQuiver
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Span.Under
open PathExtension EndpointPath

/-- A strong form of the mapping-space criterion, requiring an actual
simplicial contraction at every target. -/
def RightInitial {X : SSet.{u}} (x : X _⦋0⦌) : Prop :=
  SSet.Quasicategory X ∧ ∀ y : X _⦋0⦌, let M := Right.space x y
    ∃ (p : 𝟙_ SSet.{u} ⟶ M) (H : M ⊗ I ⟶ M),
      endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit _ ≫ p ∧ endpoint _ 1 ≫ H = 𝟙 _

namespace Ho
variable (X : SSet.{u})

abbrev V := SSet.OneTruncation₂ ((SSet.truncation 2).obj X)

def quotient : Paths (V X) ⥤ SSet.hoFunctor.obj X :=
  Cat.FreeRefl.quotientFunctor _ ⋙ SSet.Truncated.HomotopyCategory.quotientFunctor _

variable {X}
abbrev obj (x : X _⦋0⦌) := (quotient X).obj x
variable {x y z : V X}
def gen (e : x ⟶ y) : obj (X := X) x ⟶ obj (X := X) y := (quotient X).map e.toPath

theorem gen_id (x : V X) : gen (𝟙rq x) = 𝟙 _ :=
  congrArg (SSet.Truncated.HomotopyCategory.quotientFunctor ((SSet.truncation 2).obj X)).map
    (CategoryTheory.Quotient.sound _ (Cat.FreeReflRel.mk (X := x)))

theorem triangle (a : X _⦋2⦌) (f : x ⟶ y) (g : y ⟶ z) (l : x ⟶ z)
    (h₂ : X.δ 2 a = f.edge) (h₀ : X.δ 0 a = g.edge) (h₁ : X.δ 1 a = l.edge) :
    gen l = gen f ≫ gen g :=
  CategoryTheory.Quotient.sound _ (SSet.Truncated.HoRel₂.mk' (V := (SSet.truncation 2).obj X)
    a f g l h₂.symm h₀.symm h₁.symm)

private def composable (f : x ⟶ y) (g : y ⟶ z) : Fan X (1 : Fin 3) where
  face j _ := if j = 0 then g.edge else f.edge
  overlap a b h ha hb := by
    fin_cases a <;> fin_cases b <;> first
      | exact False.elim (ha rfl)
      | exact False.elim (hb rfl)
      | exact f.tgt_eq.trans g.src_eq.symm

theorem gen_comp [SSet.Quasicategory X] (f : x ⟶ y) (g : y ⟶ z) :
    ∃ l : x ⟶ z, gen l = gen f ≫ gen g := by
  obtain ⟨a,h⟩ := (composable f g).fill (by decide) (by decide)
  have h₂ : X.δ 2 a = f.edge := h 2 (by decide)
  have h₀ : X.δ 0 a = g.edge := h 0 (by decide)
  have hs : X.δ 1 (X.δ 1 a) = x := by
    have e : X.δ 1 (X.δ 2 a) = X.δ 1 (X.δ 1 a) :=
      congrFun (X.δ_comp_δ (i := (1 : Fin 2)) le_rfl) a
    rw [← e,h₂]
    exact f.src_eq
  have ht : X.δ 0 (X.δ 1 a) = z := by
    have e : X.δ 0 (X.δ 1 a) = X.δ 0 (X.δ 0 a) :=
      congrFun (X.δ_comp_δ (i := (0 : Fin 2)) le_rfl) a
    rw [e,h₀]
    exact g.tgt_eq
  exact ⟨⟨X.δ 1 a,hs,ht⟩,triangle a f g _ h₂ h₀ rfl⟩

private theorem single [SSet.Quasicategory X] (p : Quiver.Path x y) :
    ∃ f : x ⟶ y, gen f = (quotient X).map p := by
  induction p with
  | nil => exact ⟨𝟙rq x,gen_id x⟩
  | @cons y z p q ih =>
    obtain ⟨b,hb⟩ := ih
    change ∃ f : x ⟶ z, gen f = (quotient X).map (p ≫ q.toPath)
    rw [Functor.map_comp,← hb]
    exact gen_comp b q

def toRight (e : x ⟶ y) : (Right.space (S := X) x y) _⦋0⦌ := by
  refine ⟨e.edge,?_,?_⟩
  · change X.map (Right.initial 0).op e.edge = X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x
    rw [show Right.initial 0 = SimplexCategory.δ 1 by ext j : 3; fin_cases j; rfl,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply]
    exact e.src_eq
  change X.map (Right.tip 0).op e.edge = y
  rw [show Right.tip 0 = SimplexCategory.δ 0 by ext j : 3; fin_cases j; rfl]
  exact e.tgt_eq

def ofRight (e : (Right.space (S := X) x y) _⦋0⦌) : x ⟶ y := by
  refine ⟨e.val,?_,?_⟩
  · have h := e.property.1
    change X.map (Right.initial 0).op e.val = X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x at h
    rw [show Right.initial 0 = SimplexCategory.δ 1 by ext j : 3; fin_cases j; rfl,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply] at h
    exact h
  have h : X.map (Right.tip 0).op e.val = y := e.property.2
  rw [show Right.tip 0 = SimplexCategory.δ 0 by ext j : 3; fin_cases j; rfl] at h
  exact h

theorem gen_path (t : (Right.space (S := X) x y) _⦋1⦌) :
    gen (ofRight ((Right.space (S := X) x y).δ 1 t)) =
      gen (ofRight ((Right.space (S := X) x y).δ 0 t)) := by
  have e : X.δ 2 t.val = X.σ 0 x := by
    have h : X.map (Right.initial 1).op t.val = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x :=
      t.property.1
    rw [show Right.initial 1 = SimplexCategory.δ 2 by ext j : 3; fin_cases j <;> rfl,
      show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by
        ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _] at h
    exact h
  have r (i : Fin 2) : Right.extend (SimplexCategory.δ i) = SimplexCategory.δ i.castSucc := by
    ext j : 3
    induction j using Fin.lastCases with
    | last => rw [Right.extend_tip]; fin_cases i <;> rfl
    | cast j => rw [Right.extend_old]; fin_cases i <;> fin_cases j <;> rfl
  have h (i : Fin 2) : X.δ i.castSucc t.val =
      (ofRight ((Right.space (S := X) x y).δ i t)).edge :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => X.map θ.op t.val) (r i).symm
  exact (triangle t.val (𝟙rq x) _ _ e (h 0) (h 1)).trans (by rw [gen_id,Category.id_comp])


private theorem edge_path {M : SSet.{u}} (p : 𝟙_ SSet.{u} ⟶ M) (H : M ⊗ I ⟶ M)
    (h₀ : endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit _ ≫ p)
    (h₁ : endpoint _ 1 ≫ H = 𝟙 _) (e : M _⦋0⦌) :
    ∃ t : M _⦋1⦌, M.δ 1 t = p.app (op ⦋0⦌) PUnit.unit ∧ M.δ 0 t = e := by
  let a : M _⦋1⦌ × I.{u} _⦋1⦌ := (M.σ 0 e,ULift.up (𝟙 ⦋1⦌))
  have d (i : Fin 2) (v : Fin 2)
      (h : SimplexCategory.δ i = SimplexCategory.const _ _ v) :
      M.δ i (H.app _ a) = (endpoint _ v ≫ H).app _ e := by
    refine (congrFun (H.naturality (SimplexCategory.δ i).op) a).symm.trans ?_
    apply congrArg (H.app _)
    apply Prod.ext
    · change M.map (SimplexCategory.δ i).op (M.map (SimplexCategory.σ 0).op e) = e
      rw [← FunctorToTypes.map_comp_apply,← op_comp,
        show SimplexCategory.δ i ≫ SimplexCategory.σ 0 = 𝟙 _ by
          ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _,op_id,FunctorToTypes.map_id_apply]
    apply ULift.ext
    change SimplexCategory.δ i ≫ 𝟙 ⦋1⦌ = _
    rw [Category.comp_id,h]
    fin_cases v <;> rfl
  refine ⟨H.app _ a,?_,?_⟩
  · rw [d 1 0 (by ext j : 3; fin_cases j; rfl),h₀]
    rfl
  rw [d 0 1 (by ext j : 3; fin_cases j; rfl),h₁]
  rfl

theorem unique [SSet.Quasicategory X] (a : obj (X := X) x ⟶ obj (X := X) y)
    (p : 𝟙_ SSet.{u} ⟶ Right.space (S := X) x y)
    (H : Right.space (S := X) x y ⊗ I ⟶ Right.space (S := X) x y)
    (h₀ : endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit _ ≫ p)
    (h₁ : endpoint _ 1 ≫ H = 𝟙 _) :
    a = gen (ofRight (X := X) (x := x) (y := y) (p.app (op ⦋0⦌) PUnit.unit)) := by
  obtain ⟨⟨r⟩⟩ := a
  obtain ⟨f,hf⟩ := single (X := X) (x := x) (y := y) r
  obtain ⟨t,s,t'⟩ := edge_path p H h₀ h₁ (toRight f)
  have h := gen_path (X := X) (x := x) (y := y) t
  rw [s,t'] at h
  exact hf.symm.trans h.symm

end Ho

/-- The image of this vertex is initial in Mathlib's homotopy category. -/
def RightInitial.ho {X : SSet.{u}} {x : X _⦋0⦌} (h : RightInitial x) :
    IsInitial (Ho.obj (X := X) x) := by
  letI := h.1
  let f (y : SSet.hoFunctor.obj X) : Ho.obj (X := X) x ⟶ y := by
    obtain ⟨⟨y⟩⟩ := y
    exact Ho.gen (Ho.ofRight (X := X) (x := x) (y := y)
      ((h.2 y).choose.app (op ⦋0⦌) PUnit.unit))
  refine IsInitial.ofUniqueHom f ?_
  intro y a
  obtain ⟨⟨y⟩⟩ := y
  obtain ⟨H,h₀,h₁⟩ := (h.2 y).choose_spec
  exact Ho.unique (X := X) (x := x) (y := y) a _ H h₀ h₁

end GLCFoundations.CoherentNerve.Span.Under
