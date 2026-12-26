import GLCAmitsurLoopMoore
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Endomorphism

/-! Mathlib's actual path quotient. Translation by an edge modulo the
alternating boundary descends on *all* paths, including those passing
through other vertices. This gives the converse to triangle equality. -/
open CategoryTheory Simplicial Opposite
open scoped ReflQuiver
open SimplexCategory.Truncated SimplicialObject.Truncated SSet.Truncated
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section
universe u
namespace GLCAmitsurLoop
variable {k : Type u} [CommRing k] (X : SimplicialObject (ModuleCat.{u} k))

abbrev space : SSet.{u} := X ⋙ forget (ModuleCat k)
abbrev trunc := (SSet.truncation 2).obj (space X)
abbrev Vert := SSet.OneTruncation₂ (trunc X)

def paths : Paths (Vert X) ⥤ SSet.hoFunctor.obj (space X) :=
  Cat.FreeRefl.quotientFunctor _ ⋙ SSet.Truncated.HomotopyCategory.quotientFunctor _

def origin : Vert X := (0 : X _⦋0⦌)
abbrev base := (paths X).obj (origin X)
abbrev piOne := CategoryTheory.Aut (base X)

variable {x y z : Vert X}

def gen (a : x ⟶ y) : (paths X).obj x ⟶ (paths X).obj y := (paths X).map a.toPath

theorem gen_id (v : Vert X) : gen X (𝟙rq v) = 𝟙 _ :=
  congrArg (SSet.Truncated.HomotopyCategory.quotientFunctor (trunc X)).map
    (CategoryTheory.Quotient.sound _ (Cat.FreeReflRel.mk (X := v)))

theorem gen_triangle (a : x ⟶ y) (b : y ⟶ z) (c : x ⟶ z) (t : X _⦋2⦌)
    (hf : (X.δ 2).hom t = a.edge) (hg : (X.δ 0).hom t = b.edge)
    (hh : (X.δ 1).hom t = c.edge) : gen X c = gen X a ≫ gen X b :=
  CategoryTheory.Quotient.sound _ (HoRel₂.mk' (V := trunc X) t a b c hf.symm hg.symm hh.symm)

abbrev d (i : Fin 2) := (X.δ i).hom
abbrev s := (X.σ (0 : Fin 1)).hom
abbrev D (i : Fin 3) := (X.δ i).hom
abbrev S (i : Fin 2) := (X.σ i).hom

theorem ds0 (a : X _⦋0⦌) : d X 0 (s X a) = a :=
  congrArg (fun f => ModuleCat.Hom.hom f a) (X.δ_comp_σ_self (i := (0 : Fin 1)))
theorem ds1 (a : X _⦋0⦌) : d X 1 (s X a) = a :=
  congrArg (fun f => ModuleCat.Hom.hom f a) (X.δ_comp_σ_succ (i := (0 : Fin 1)))
theorem ds00 (a : X _⦋1⦌) : D X 0 (S X 0 a) = a :=
  congrArg (fun f => ModuleCat.Hom.hom f a) (X.δ_comp_σ_self (i := (0 : Fin 2)))
theorem ds10 (a : X _⦋1⦌) : D X 1 (S X 0 a) = a :=
  congrArg (fun f => ModuleCat.Hom.hom f a) (X.δ_comp_σ_succ (i := (0 : Fin 2)))
theorem ds11 (a : X _⦋1⦌) : D X 1 (S X 1 a) = a :=
  congrArg (fun f => ModuleCat.Hom.hom f a) (X.δ_comp_σ_self (i := (1 : Fin 2)))
theorem ds21 (a : X _⦋1⦌) : D X 2 (S X 1 a) = a :=
  congrArg (fun f => ModuleCat.Hom.hom f a) (X.δ_comp_σ_succ (i := (1 : Fin 2)))
theorem ds01 (a : X _⦋1⦌) : D X 0 (S X 1 a) = s X (d X 0 a) :=
  congrArg (fun f => ModuleCat.Hom.hom f a)
    (X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide))
theorem ds20 (a : X _⦋1⦌) : D X 2 (S X 0 a) = s X (d X 1 a) :=
  congrArg (fun f => ModuleCat.Hom.hom f a)
    (X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide))

/-- The path invariant takes values in all edges modulo triangle boundaries. -/
def alt : X _⦋2⦌ →ₗ[k] X _⦋1⦌ := D X 0 - D X 1 + D X 2
abbrev weight := (LinearMap.range (alt X)).mkQ

theorem weight_triangle (t : X _⦋2⦌) :
    weight X (D X 1 t) = weight X (D X 2 t) + weight X (D X 0 t) := by
  have h : weight X (alt X t) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨t, rfl⟩
  change weight X (D X 0 t - D X 1 t + D X 2 t) = 0 at h
  rw [map_add, map_sub] at h
  rw [sub_add_eq_add_sub, sub_eq_zero] at h
  exact h.symm.trans (add_comm _ _)

theorem weight_id (v : X _⦋0⦌) : weight X (s X v) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨S X 0 (s X v), ?_⟩
  change D X 0 _ - D X 1 _ + D X 2 _ = _
  rw [ds00, ds10, ds20, ds1, sub_self, zero_add]

def translate : Vert X ⥤q Type u where
  obj _ := X _⦋1⦌ ⧸ LinearMap.range (alt X)
  map a t := t + weight X a.edge

private def free {V : SSet.Truncated.{u} 2} (φ : SSet.OneTruncation₂ V ⥤q Type u)
    (hid : ∀ v, φ.map (𝟙rq v) = 𝟙 _) : Cat.FreeRefl (SSet.OneTruncation₂ V) ⥤ Type u :=
  CategoryTheory.Quotient.lift Cat.FreeReflRel (Paths.lift φ) (by
    intro x y f g h
    cases h
    rw [Paths.lift_toPath, Paths.lift_nil]
    exact hid _)

private def descend {V : SSet.Truncated.{u} 2} (φ : SSet.OneTruncation₂ V ⥤q Type u)
    (hid : ∀ v, φ.map (𝟙rq v) = 𝟙 _) (hc : ∀ a : V _⦋2⦌₂,
      φ.map (ev02₂ a) = φ.map (ev01₂ a) ≫ φ.map (ev12₂ a)) :
    V.HomotopyCategory ⥤ Type u :=
  CategoryTheory.Quotient.lift HoRel₂ (free φ hid) (by
    rintro _ _ _ _ ⟨a⟩
    change (Paths.lift φ).map (ev02₂ a).toPath =
      (Paths.lift φ).map ((ev01₂ a).toPath.cons (ev12₂ a))
    rw [Paths.lift_toPath, Paths.lift_cons, Paths.lift_toPath]
    exact hc a)

def invariant : SSet.hoFunctor.obj (space X) ⥤ Type u :=
  descend (translate X) (by
    intro v
    funext t
    change (show X _⦋1⦌ ⧸ LinearMap.range (alt X) from t) + weight X (s X v) = t
    rw [weight_id, add_zero]) (by
    intro a
    funext t
    change (show X _⦋1⦌ ⧸ LinearMap.range (alt X) from t) + weight X (D X 1 a) =
      (show X _⦋1⦌ ⧸ LinearMap.range (alt X) from t) + weight X (D X 2 a) + weight X (D X 0 a)
    rw [weight_triangle, add_assoc])

theorem detect (a b : x ⟶ y) (h : gen X a = gen X b) :
    weight X a.edge = weight X b.edge := by
  have e := congrArg (invariant X).map h
  change (Paths.lift (translate X)).map a.toPath = (Paths.lift (translate X)).map b.toPath at e
  rw [Paths.lift_toPath, Paths.lift_toPath] at e
  have z := congrFun e (0 : X _⦋1⦌ ⧸ LinearMap.range (alt X))
  change 0 + weight X a.edge = 0 + weight X b.edge at z
  simpa only [zero_add] using z

theorem normalized_boundary (a b : basedEdges X) (e : weight X a.val = weight X b.val) :
    edgeClass X a = edgeClass X b := by
  apply (edgeClass_eq_iff X a b).mpr
  obtain ⟨t,ht⟩ := (Submodule.Quotient.eq _).mp e
  change D X 0 t - D X 1 t + D X 2 t = a.val - b.val at ht
  have ss : d X 0 (D X 0 t) = d X 0 (D X 1 t) :=
    congrArg (fun f => ModuleCat.Hom.hom f t) (X.δ_comp_δ_self (i := (0 : Fin 2)))
  have v : d X 0 (D X 2 t) = 0 := by
    have h := congrArg (d X 0) ht
    rw [map_add, map_sub, map_sub, ss, sub_self, zero_add, show d X 0 a.val = 0 from a.property.1,
      show d X 0 b.val = 0 from b.property.1, sub_self] at h
    exact h
  let u := t - S X 1 (D X 2 t)
  have w : D X 2 u = 0 := by unfold u; rw [map_sub, ds21, sub_self]
  have j : d X 1 (D X 1 u) = d X 1 (D X 2 u) :=
    congrArg (fun f => ModuleCat.Hom.hom f u) (X.δ_comp_δ_self (i := (1 : Fin 2)))
  refine ⟨u - S X 0 (D X 1 u), ?_, ?_, ?_⟩
  · change D X 1 _ = _
    rw [map_sub, ds10, sub_self]
  · change D X 2 _ = _
    rw [map_sub, ds20, j, w, map_zero, map_zero, sub_zero]
  · change D X 0 _ = _
    rw [map_sub, ds00]
    unfold u
    rw [map_sub, ds01, v, map_zero, sub_zero, map_sub, ds11, sub_sub_eq_add_sub,
      ← ht, sub_add_eq_add_sub]

end GLCAmitsurLoop
