import GLCTorusColumns

/-! # Totalization by finite diagonals and normalized columns

A degree n array is zero off p + q = n. Both indices are natural numbers,
so this is the finite diagonal even though ambient arrays have no bound.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
variable {k : Type u} [Field k]

variable {X Y : Double k} {n : ℕ}

def On (n : ℕ) (x : Grid X) : Prop := ∀ p q, p + q ≠ n → x p q = 0

def diagonal (X : Double k) (n : ℕ) : Submodule k (Grid X) where
  carrier := {x | On n x}
  zero_mem' _ _ _ := rfl
  add_mem' := by
    intro x y hx hy p q h
    rw [Pi.add_apply, Pi.add_apply, hx p q h, hy p q h, zero_add]
  smul_mem' := by
    intro a x hx p q h
    rw [Pi.smul_apply, Pi.smul_apply, hx p q h, smul_zero]

theorem on_D {x : Grid X} (hx : On n x) : On (n+1) (D X x) := by
  intro p q h
  rw [D, LinearMap.add_apply, Pi.add_apply, Pi.add_apply]
  have a : hor X x p q = 0 := by
    cases p with
    | zero => rfl
    | succ i => rw [hor_succ, hx i q (by omega), map_zero]
  rw [a, zero_add]
  cases q with
  | zero => rfl
  | succ j => rw [ver_succ, hx p j (by omega), map_zero, smul_zero]

theorem on_along (f : X ⟶ Y) {x : Grid X} (hx : On n x) : On n (along f x) := by
  intro p q h
  rw [along_apply, hx p q h, map_zero]

abbrev term (X : Double k) (n : ℕ) := ModuleCat.of k (diagonal X n)

def differential (X : Double k) (n : ℕ) : term X n ⟶ term X (n+1) :=
  ModuleCat.ofHom ((D X).restrict (p := diagonal X n) (q := diagonal X (n+1))
    (fun _ h => on_D h))

theorem differential_sq (X : Double k) (n : ℕ) :
    differential X n ≫ differential X (n+1) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (D_sq x.val))

def total (X : Double k) : Col k :=
  CochainComplex.of (term X) (differential X) (differential_sq X)

theorem total_d (X : Double k) (n : ℕ) : (total X).d n (n+1) = differential X n :=
  CochainComplex.of_d _ _ _ n

def totalMap (f : X ⟶ Y) : total X ⟶ total Y :=
  CochainComplex.ofHom _ _ (differential_sq X) _ _ (differential_sq Y)
    (fun n => ModuleCat.ofHom ((along f).restrict (p := diagonal X n) (q := diagonal Y n)
      (fun _ h => on_along f h)))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (along_D f x.val)))

def totalFunctor (k : Type u) [Field k] : Double k ⥤ Col k where
  obj := total
  map f := totalMap f
  map_id _ := by rfl
  map_comp _ _ := by rfl

abbrev Diagram (k : Type u) [Field k] := CosimplicialObject (Col k)

def normalizedTotal (X : Diagram k) := total (normalized X)

def onTotals {A B : Diagram k} (f : A ⟶ B) : normalizedTotal A ⟶ normalizedTotal B :=
  totalMap (normalizedMap f)

theorem normalized_column_quasiIso {A B : Diagram k} (f : A ⟶ B) (p : ℕ)
    [QuasiIso (f.app ⦋p⦌)] : QuasiIso ((normalizedMap f).f p) := by
  let F := HomologicalComplex.eval (Col k) (ComplexShape.up ℕ) p
  have h : RetractArrow ((normalizedMap f).f p) (f.app ⦋p⦌) :=
    (normalizationRetract f).map F.mapArrow
  exact quasiIso_of_retractArrow h

theorem normalized_total_quasiIso {A B : Diagram k} (f : A ⟶ B)
    [QuasiIso (totalMap (fullMap f))] : QuasiIso (onTotals f) := by
  have h : RetractArrow (onTotals f) (totalMap (fullMap f)) :=
    (normalizationRetract f).map (totalFunctor k).mapArrow
  exact quasiIso_of_retractArrow h

end
end GLCTorusTotal
