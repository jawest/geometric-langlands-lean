import GLCCylinderSquare

/-!
# Contractibility passes to a retract along a left fibration

For q → r → q with diagonal id, lift a square whose lower triangle
is constant and whose upper triangle is the given retraction.
The top edge ends at the original family over q. A second relative
lift transports the contraction over r back to q.
-/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable (p : E ⟶ X) (q : X _⦋0⦌)

def point (t : SimplexCategoryᵒᵖ) := X.map (t.unop.const _ 0).op q

def fiber : E.Subcomplex where
  obj t x := p.app t x = point q t
  map := by
    intro t s φ x h
    refine (congrFun (p.naturality φ) x).trans ?_
    change p.app t x = point q t at h
    change X.map φ (p.app t x) = _
    rw [h,point,← FunctorToTypes.map_comp_apply]
    rfl

def Shrinks (M : SSet.{u}) : Prop :=
  ∃ (c : 𝟙_ SSet.{u} ⟶ M) (H : M ⊗ I ⟶ M),
    (∀ t x, H.app t (x,clock t 0) = x) ∧
    ∀ t x, H.app t (x,clock t 1) = c.app t PUnit.unit

variable {p q} {r : X _⦋0⦌}

def route (a : X _⦋1⦌) (i : I.obj t) := X.map i.down.op a

theorem route_start {a : X _⦋1⦌} (e : X.δ 1 a = q) :
    route a (clock t 0) = point q t := by
  rw [← e,point]
  change _ = X.map _ (X.map (SimplexCategory.δ 1).op a)
  rw [← FunctorToTypes.map_comp_apply]
  rfl

theorem route_end {a : X _⦋1⦌} (e : X.δ 0 a = q) :
    route a (clock t 1) = point q t := by
  rw [← e,point]
  change _ = X.map _ (X.map (SimplexCategory.δ 0).op a)
  rw [← FunctorToTypes.map_comp_apply]
  rfl

theorem route_id (i : I.obj t) : route (X.σ 0 q) i = point q t := by
  change X.map _ (X.map (SimplexCategory.σ 0).op q) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,point]
  exact congrArg (fun θ : t.unop ⟶ ⦋0⦌ => X.map θ.op q)
    (by ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _)

def along (M : SSet.{u}) (a : X _⦋1⦌) : M ⊗ I ⟶ X where
  app _ z := route a z.2
  naturality := by
    intro t s φ
    funext z
    exact FunctorToTypes.map_comp_apply X z.2.down.op φ a

variable (hp : Left p)
include hp in
theorem advance (a : X _⦋1⦌) (e : X.δ 1 a = q) (m : M ⟶ (fiber p q : SSet)) :
    ∃ H : M ⊗ I ⟶ E, (∀ t x i, p.app t (H.app t (x,i)) = route a i) ∧
      ∀ t x, H.app t (x,clock t 0) = (m.app t x).val := by
  let N : M.Subcomplex := ⊥
  let z : (N : SSet) ⊗ I ⟶ E := {
    app _ x := False.elim x.1.property
    naturality := by intro t s φ; funext x; exact False.elim x.1.property }
  obtain ⟨H,r,h,_⟩ := lift hp N (along M a) (m ≫ (fiber p q).ι) z
    (fun t x => (m.app t x).property.trans (route_start e).symm)
    (fun _ x => False.elim x.property) (fun _ x => False.elim x.property)
  exact ⟨H,fun t x i => congrFun (NatTrans.congr_app r t) (x,i),h⟩

variable (a : X _⦋2⦌) (h : X.δ 1 a = X.σ 0 q)
local notation "z" => X.σ 0 (X.σ 0 q)
private theorem diag (h : X.δ 1 a = X.σ 0 q) : X.δ 1 z = X.δ 1 a :=
  (congrFun (X.δ_comp_σ_succ (i := (0 : Fin 2))) _).trans h.symm

include h in
theorem around (e : X.δ 1 (X.δ 2 a) = q) (m : M ⟶ (fiber p q : SSet)) (hp : Left p) :
    ∃ H : M ⊗ I ⟶ E, (∀ t x i, p.app t (H.app t (x,i)) = route (X.δ 0 a) i) ∧
      ∀ t x, H.app t (x,clock t 1) = (m.app t x).val := by
  obtain ⟨L,hL,eL⟩ := advance hp (X.δ 2 a) e m
  let f : M ⊗ I ⟶ E := {
    app t u := (m.app t u.1).val
    naturality := fun _ _ φ => funext (fun x =>
      congrArg Subtype.val (congrFun (m.naturality φ) x.1)) }
  let b := ConeTrack.glue z a (diag a h)
  let g (j : Fin 2) := if j = 0 then L else f
  have hz : X.δ 2 z = X.σ 0 q := by
    refine (congrFun (X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1))
      (by decide)) _).trans ?_
    exact congrArg (X.σ 0) (congrFun (X.δ_comp_σ_succ (i := (0 : Fin 1))) q)
  have hf (t) (x : M.obj t) (i : I.obj t) :
      p.app t (f.app t (x,i)) = b.app t (i,clock t 0) := by
    refine (m.app t x).property.trans ?_
    symm
    refine (KanSquare.run_naturality z a (diag a h) (𝟙 _) (SimplexCategory.const _ _ 0)
      i.down).trans ?_
    rw [KanSquare.run_start_left,hz]
    exact route_id i
  have hg (j : Fin 2) (t) (x : M.obj t) (i : I.obj t) :
      p.app t ((g j).app t (x,i)) = b.app t (clock t j,i) := by
    fin_cases j
    · refine (hL t x i).trans ?_
      symm
      refine (KanSquare.run_naturality z a (diag a h) (SimplexCategory.const _ _ 0) (𝟙 _)
        i.down).trans ?_
      rw [KanSquare.run_start_right z a (diag a h)]
      rfl
    refine (m.app t x).property.trans ?_
    symm
    refine (KanSquare.run_one_left z a i.down).trans ?_
    rw [show X.δ 0 z = X.σ 0 q from congrFun (X.δ_comp_σ_self (i := (0 : Fin 2))) _]
    exact route_id i
  obtain ⟨H,r,u⟩ := square hp b f g hf hg (by
    intro j t x
    fin_cases j
    · exact eL t x
    rfl)
  exact ⟨H,fun t x i => (r t x i).trans (KanSquare.run_one_right z a (diag a h) i.down),u 1⟩

def inside (f : M ⟶ E) (e : ∀ t x, p.app t (f.app t x) = point q t) :
    M ⟶ (fiber p q : SSet) where
  app t x := ⟨_,e t x⟩
  naturality := fun _ _ φ => funext (fun x => Subtype.ext (congrFun (f.naturality φ) x))

include hp h in
theorem retract (e : X.δ 1 (X.δ 2 a) = q) (l : X.δ 1 (X.δ 0 a) = r)
    (v : X.δ 0 (X.δ 0 a) = q) (hr : Shrinks (fiber p r : SSet)) :
    Shrinks (fiber p q : SSet) := by
  let B : SSet := fiber p q
  obtain ⟨H,hH,u⟩ := around a h e (𝟙 B) hp
  let m : B ⟶ (fiber p r : SSet) := inside (endpoint _ 0 ≫ H)
    (fun t x => (hH t x _).trans (route_start l))
  obtain ⟨C,F,f₀,f₁⟩ := hr
  obtain ⟨R,hR,eR⟩ := advance hp (X.δ 0 a) l C
  let f := (m ▷ I) ≫ F ≫ (fiber p r).ι
  let b : I ⊗ I ⟶ X := along I (X.δ 0 a)
  let g (j : Fin 2) := if j = 0 then H else (ChosenFiniteProducts.toUnit B ▷ I) ≫ R
  have hf (t) (x : B.obj t) (i : I.obj t) :
      p.app t (f.app t (x,i)) = b.app t (i,clock t 0) :=
    (F.app t (m.app t x,i)).property.trans (route_start l).symm
  have hg (j : Fin 2) (t) (x : B.obj t) (i : I.obj t) :
      p.app t ((g j).app t (x,i)) = b.app t (clock t j,i) := by
    fin_cases j
    · exact hH t x i
    exact hR t PUnit.unit i
  obtain ⟨W,w,d⟩ := square hp b f g hf hg (by
    intro j t x
    fin_cases j
    · exact congrArg Subtype.val (f₀ t (m.app t x)).symm
    exact (eR t PUnit.unit).trans (congrArg Subtype.val (f₁ t (m.app t x)).symm))
  refine ⟨inside (endpoint _ 1 ≫ R) (fun t x => (hR t x _).trans (route_end v)),
    inside W (fun t x => (w t x.1 x.2).trans (route_end v)),?_,?_⟩
  · intro t x
    exact Subtype.ext ((d 0 t x).trans (u t x))
  intro t x
  exact Subtype.ext (d 1 t x)
end GLCFoundations.Cylinder
