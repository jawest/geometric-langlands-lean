import Lean

/-!
# GLC I §1.4: the ordinary-categorical adjunction calculation

These definitions model the ordinary categorical part only. The paper uses
DG categories and derived mapping objects. This file assumes the geometric
inputs and does not claim to construct them.
-/

namespace GLC1

universe u v w z

structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

structure Functor (C : Cat.{u,v}) (D : Cat.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

variable {S : Cat.{u,v}} {A : Cat.{w,z}}

/-- For each M, a chosen representing object of Hom_A(F(-), M).
Naturality in M is not assumed; it will follow from the construction. -/
structure Representations (F : Functor S A) where
  obj : A.Obj → S.Obj
  hom : ∀ {s : S.Obj} {M : A.Obj}, A.Hom (F.obj s) M → S.Hom s (obj M)
  inv : ∀ {s : S.Obj} {M : A.Obj}, S.Hom s (obj M) → A.Hom (F.obj s) M
  hom_inv : ∀ {s : S.Obj} {M : A.Obj} (f : S.Hom s (obj M)), hom (inv f) = f
  inv_hom : ∀ {s : S.Obj} {M : A.Obj} (f : A.Hom (F.obj s) M), inv (hom f) = f
  inv_precomp : ∀ {s t : S.Obj} {M : A.Obj}
    (g : S.Hom s t) (f : S.Hom t (obj M)),
    inv (S.comp g f) = A.comp (F.map g) (inv f)

namespace Representations

variable {F : Functor S A} (r : Representations F)

theorem hom_injective {s : S.Obj} {M : A.Obj}
    {f g : A.Hom (F.obj s) M} (h : r.hom f = r.hom g) : f = g := by
  have h' := congrArg (fun k : S.Hom s (r.obj M) => r.inv k) h
  change r.inv (r.hom f) = r.inv (r.hom g) at h'
  rwa [r.inv_hom, r.inv_hom] at h'

theorem inv_injective {s : S.Obj} {M : A.Obj}
    {f g : S.Hom s (r.obj M)} (h : r.inv f = r.inv g) : f = g := by
  have h' := congrArg (fun k : A.Hom (F.obj s) M => r.hom k) h
  change r.hom (r.inv f) = r.hom (r.inv g) at h'
  rwa [r.hom_inv, r.hom_inv] at h'

/-- The universal element of the representing object. -/
def counit (M : A.Obj) : A.Hom (F.obj (r.obj M)) M :=
  r.inv (S.id (r.obj M))

/-- The right adjoint on morphisms, induced by postcomposition. -/
def rightMap {M N : A.Obj} (f : A.Hom M N) : S.Hom (r.obj M) (r.obj N) :=
  r.hom (A.comp (r.counit M) f)

theorem inv_rightMap {M N : A.Obj} (f : A.Hom M N) :
    r.inv (r.rightMap f) = A.comp (r.counit M) f :=
  r.inv_hom _

theorem inv_as_counit {s : S.Obj} {M : A.Obj} (g : S.Hom s (r.obj M)) :
    r.inv g = A.comp (F.map g) (r.counit M) := by
  have h := r.inv_precomp g (S.id (r.obj M))
  rwa [S.comp_id] at h

theorem inv_postcomp {s : S.Obj} {M N : A.Obj}
    (g : S.Hom s (r.obj M)) (f : A.Hom M N) :
    r.inv (S.comp g (r.rightMap f)) = A.comp (r.inv g) f := by
  rw [r.inv_precomp, r.inv_rightMap, r.inv_as_counit g, A.assoc]

/-- The coarse right-adjoint functor, given the representability hypotheses. -/
def coarse : Functor A S where
  obj := r.obj
  map := r.rightMap
  map_id := by
    intro M
    apply r.inv_injective
    change r.inv (r.rightMap (A.id M)) = r.inv (S.id (r.obj M))
    rw [r.inv_rightMap, A.comp_id]
    rfl
  map_comp := by
    intro M N P f g
    apply r.inv_injective
    change r.inv (r.rightMap (A.comp f g)) = r.inv (S.comp (r.rightMap f) (r.rightMap g))
    rw [r.inv_rightMap, r.inv_postcomp, r.inv_rightMap, A.assoc]

/-- Naturality of the adjunction bijection in the automorphic variable. -/
theorem hom_postcomp {s : S.Obj} {M N : A.Obj}
    (g : A.Hom (F.obj s) M) (f : A.Hom M N) :
    r.hom (A.comp g f) = S.comp (r.hom g) (r.rightMap f) := by
  apply r.inv_injective
  rw [r.inv_postcomp, r.inv_hom, r.inv_hom]

/-- Naturality of the adjunction bijection in the spectral variable. -/
theorem hom_precomp {s t : S.Obj} {M : A.Obj}
    (g : S.Hom s t) (f : A.Hom (F.obj t) M) :
    r.hom (A.comp (F.map g) f) = S.comp g (r.hom f) := by
  apply r.inv_injective
  rw [r.inv_precomp, r.inv_hom, r.inv_hom]

/-- The unit is the transpose of the identity on the orbit of s. -/
def unitAt (s : S.Obj) : S.Hom s (r.obj (F.obj s)) :=
  r.hom (A.id (F.obj s))

theorem left_triangle (s : S.Obj) :
    A.comp (F.map (r.unitAt s)) (r.counit (F.obj s)) = A.id (F.obj s) := by
  rw [← r.inv_as_counit, unitAt, r.inv_hom]

theorem right_triangle (M : A.Obj) :
    S.comp (r.unitAt (r.obj M)) (r.rightMap (r.counit M)) = S.id (r.obj M) := by
  apply r.inv_injective
  rw [r.inv_postcomp, unitAt, r.inv_hom, A.id_comp]
  rfl

/-- Evaluate the Hom adjunction at the spectral unit.
The input i identifies F(unit) with the Whittaker vacuum W; j is its inverse. -/
def globalToWhittaker (unit : S.Obj) {W M : A.Obj} (i : A.Hom W (F.obj unit))
    (f : S.Hom unit (r.obj M)) : A.Hom W M :=
  A.comp i (r.inv f)

def whittakerToGlobal (unit : S.Obj) {W M : A.Obj} (j : A.Hom (F.obj unit) W)
    (f : A.Hom W M) : S.Hom unit (r.obj M) :=
  r.hom (A.comp j f)

theorem global_whittaker_left (unit : S.Obj) {W M : A.Obj}
    (i : A.Hom W (F.obj unit)) (j : A.Hom (F.obj unit) W)
    (hji : A.comp j i = A.id (F.obj unit)) (f : S.Hom unit (r.obj M)) :
    r.whittakerToGlobal unit j (r.globalToWhittaker unit i f) = f := by
  unfold whittakerToGlobal globalToWhittaker
  rw [← A.assoc, hji, A.id_comp, r.hom_inv]

theorem global_whittaker_right (unit : S.Obj) {W M : A.Obj}
    (i : A.Hom W (F.obj unit)) (j : A.Hom (F.obj unit) W)
    (hij : A.comp i j = A.id W) (f : A.Hom W M) :
    r.globalToWhittaker unit i (r.whittakerToGlobal unit j f) = f := by
  unfold globalToWhittaker whittakerToGlobal
  rw [r.inv_hom, ← A.assoc, hij, A.id_comp]

/-- Naturality of the global-sections / Whittaker identification. -/
theorem global_whittaker_natural (unit : S.Obj) {W M N : A.Obj}
    (i : A.Hom W (F.obj unit)) (f : S.Hom unit (r.obj M)) (g : A.Hom M N) :
    r.globalToWhittaker unit i (S.comp f (r.rightMap g)) =
      A.comp (r.globalToWhittaker unit i f) g := by
  unfold globalToWhittaker
  rw [r.inv_postcomp, A.assoc]

end Representations
/-- A sanity check: identity orbit, every object representing itself. -/
def identityFunctor (C : Cat.{u,v}) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def identityRepresentations (C : Cat.{u,v}) : Representations (identityFunctor C) where
  obj := fun X => X
  hom := fun f => f
  inv := fun f => f
  hom_inv := fun _ => rfl
  inv_hom := fun _ => rfl
  inv_precomp := fun _ _ => rfl

example (C : Cat.{u,v}) {X Y : C.Obj} (f : C.Hom X Y) :
    (identityRepresentations C).coarse.map f = f :=
  C.id_comp f

end GLC1
