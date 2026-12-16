import GLCCylinderSlice

/-! # Relative square lifting with three prescribed sides -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {p : E ⟶ X} (hp : Left p)

theorem bottom_eq {b : I.{u}.obj t} (h : bottom b) : b = clock t 0 := by
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  exact h j

include hp in
theorem lift (A : M.Subcomplex) (b : M ⊗ I ⟶ X) (f : M ⟶ E)
    (g : (A : SSet) ⊗ I ⟶ E)
    (hf : ∀ t x, p.app t (f.app t x) = b.app t (x,clock t 0))
    (hg : ∀ t (x : A.obj t) i, p.app t (g.app t (x,i)) = b.app t (x.val,i))
    (he : ∀ t (x : A.obj t), g.app t (x,clock t 0) = f.app t x.val) :
    ∃ H : M ⊗ I ⟶ E, H ≫ p = b ∧
      (∀ t x, H.app t (x,clock t 0) = f.app t x) ∧
      ∀ t (x : A.obj t) i, H.app t (x.val,i) = g.app t (x,i) := by
  let w (t) (x : M.obj t) (i : I.obj t) :=
    if h : x ∈ A.obj t then g.app t (⟨x,h⟩,i) else f.app t x
  have old (t) (x : M.obj t) (i : I.obj t) (h : x ∈ A.obj t) :
      w t x i = g.app t (⟨x,h⟩,i) := dif_pos h
  have start (t) (x : M.obj t) : w t x (clock t 0) = f.app t x := by
    unfold w
    split
    · exact he _ _
    rfl
  have part : ∃ u : Part p b, u.dom = slab A ∧
      ∀ t x (h : x ∈ u.dom.obj t), u.val x h = w t x.1 x.2 := by
    refine ⟨⟨slab A,fun {t} x _ => w t x.1 x.2,?_,?_⟩,rfl,fun _ _ _ => rfl⟩
    · rintro t s φ ⟨x,i⟩ (h|h)
      · change w s (M.map φ x) (I.map φ i) = E.map φ (w t x i)
        rw [old s _ _ (A.map φ h),old t _ _ h]
        exact congrFun (g.naturality φ) (⟨x,h⟩,i)
      change bottom i at h
      change w s (M.map φ x) (I.map φ i) = E.map φ (w t x i)
      rw [bottom_eq h]
      change w s (M.map φ x) (clock s 0) = E.map φ (w t x (clock t 0))
      rw [start,start]
      exact congrFun (f.naturality φ) x
    rintro t ⟨x,i⟩ (h|h)
    · change p.app t (w t x i) = _
      rw [old t _ _ h]
      exact hg _ _ _
    change bottom i at h
    change p.app t (w t x i) = b.app t (x,i)
    rw [bottom_eq h]
    exact (congrArg (p.app t) (start t x)).trans (hf _ _)
  obtain ⟨u,h,e⟩ := part
  obtain ⟨H,hH,r⟩ := u.extend hp ⟨_,h⟩
  refine ⟨H,hH,fun t x => ?_,fun t x i => ?_⟩
  · have q : (x,clock t 0) ∈ u.dom.obj t := by rw [h]; exact .inr (fun _ => rfl)
    exact (r t _ q).trans ((e t _ q).trans (start t x))
  have q : (x.val,i) ∈ u.dom.obj t := by rw [h]; exact .inl x.property
  exact (r t _ q).trans ((e t _ q).trans (old t x.val i x.property))

def sides (M : SSet.{u}) : (M ⊗ I : SSet).Subcomplex where
  obj t z := ∃ j, z.2 = clock t j
  map φ _ h := by
    obtain ⟨j,h⟩ := h
    exact ⟨j,congrArg (I.map φ) h⟩

def side {z : (M ⊗ I : SSet).obj t} (h : z ∈ (sides M).obj t) := h.choose
theorem side_eq {z : (M ⊗ I : SSet).obj t} (h : z ∈ (sides M).obj t) {j}
    (e : z.2 = clock t j) : side h = j :=
  congrArg (fun b : I.obj t => b.down.toOrderHom 0) (h.choose_spec.symm.trans e)

include hp in
theorem square (b : I ⊗ I ⟶ X) (f : M ⊗ I ⟶ E) (g : Fin 2 → (M ⊗ I ⟶ E))
    (hf : ∀ t x i, p.app t (f.app t (x,i)) = b.app t (i,clock t 0))
    (hg : ∀ j t x i, p.app t ((g j).app t (x,i)) = b.app t (clock t j,i))
    (he : ∀ j t x, (g j).app t (x,clock t 0) = f.app t (x,clock t j)) :
    ∃ H : M ⊗ I ⟶ E, (∀ t x i, p.app t (H.app t (x,i)) = b.app t (i,clock t 1)) ∧
      ∀ j t x, H.app t (x,clock t j) = (g j).app t (x,clock t 1) := by
  let a : (M ⊗ I) ⊗ I ⟶ X := {
    app t z := b.app t (z.1.2,z.2)
    naturality := fun _ _ φ => funext (fun z => congrFun (b.naturality φ) (z.1.2,z.2)) }
  let v : ((sides M) : SSet) ⊗ I ⟶ E := {
    app t z := (g (side z.1.property)).app t (z.1.val.1,z.2)
    naturality := by
      intro t s φ
      funext z
      let x := z.1
      have e : side ((sides M).map φ x.property) = side x.property :=
        side_eq _ (congrArg (I.map φ) x.property.choose_spec)
      change (g (side ((sides M).map φ x.property))).app s _ = _
      rw [e]
      exact congrFun ((g (side x.property)).naturality φ) (x.val.1,z.2) }
  have r (t) (x : (sides M).obj t) (i) : p.app t (v.app t (x,i)) = a.app t (x.val,i) :=
    (hg _ _ _ _).trans (congrArg (fun j => b.app t (j,i)) x.property.choose_spec.symm)
  have q (t) (x : (sides M).obj t) : v.app t (x,clock t 0) = f.app t x.val :=
    (he _ _ _).trans (congrArg (fun j => f.app t (x.val.1,j)) x.property.choose_spec.symm)
  obtain ⟨w,hw,_,ew⟩ := lift hp (sides M) a f v (fun _ _ => hf _ _ _) r q
  refine ⟨endpoint _ 1 ≫ w,fun t x i =>
    congrFun (NatTrans.congr_app hw t) ((x,i),clock t 1),fun j t x => ?_⟩
  let z : (sides M).obj t := ⟨(x,clock t j),j,rfl⟩
  exact (ew t z (clock t 1)).trans (congrArg (fun l => (g l).app t (x,clock t 1))
    (side_eq z.property (j := j) rfl))
end GLCFoundations.Cylinder
