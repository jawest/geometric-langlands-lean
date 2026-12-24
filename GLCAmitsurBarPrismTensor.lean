import GLCAmitsurBarPrism

/-! Read a semilinear entry on the generator and extend it back to tensors. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarPrism
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k l : SimplexCategory}

variable {X Y : Complex A} {m n : ℕ}
abbrev stage (B : Type u) [CommRing B] [Algebra A B] (X : Complex A)
    (i : SimplexCategory) := (diagramOf B X).obj i

def gen (B : Type u) [CommRing B] [Algebra A B] (X : Complex A)
    (i : SimplexCategory) (m : ℕ) : X.X m ⟶ (stage B X i).X m :=
  ModuleCat.ofHom (TensorProduct.mk A _ _ 1)

theorem gen_op (B : Type u) [CommRing B] [Algebra A B] (X : Complex A)
    (a : i ⟶ j) (m : ℕ) : gen B X i m ≫ ((diagramOf B X).map a).f m = gen B X j m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change changeOf A B a 1 ⊗ₜ[A] x = (1 : Pow A B j) ⊗ₜ[A] x
  rw [map_one]

def actAt (Y : Complex A) (a : i ⟶ j) (n : ℕ) :
    Pow A B i →ₗ[A] End ((stage B Y j).X n) where
  toFun b := (action Y j.len (changeOf A B a b)).f n
  map_add' b c := by rw [map_add, map_add, HomologicalComplex.add_f_apply]
  map_smul' d b := by rw [map_smul, map_smul, HomologicalComplex.smul_f_apply, RingHom.id_apply]

def prolong (X Y : Complex A) (a : i ⟶ j) (m n : ℕ)
    (f : X.X m ⟶ (stage B Y j).X n) : (stage B X i).X m ⟶ (stage B Y j).X n :=
  ModuleCat.ofHom (TensorProduct.lift {
    toFun := fun b => (f ≫ actAt (B := B) Y a n b).hom
    map_add' := by intro b c; rw [map_add, Preadditive.comp_add, ModuleCat.hom_add]
    map_smul' := by intro d b; rw [map_smul, Linear.comp_smul, ModuleCat.hom_smul,
      RingHom.id_apply] })

theorem prolong_gen (a : i ⟶ j) (f : X.X m ⟶ (stage B Y j).X n) :
    gen B X i m ≫ prolong X Y a m n f = f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (action Y j.len (changeOf A B a 1)).f n (f x) = f x
  rw [map_one, map_one]
  rfl

theorem prolong_zero (a : i ⟶ j) : prolong (B := B) X Y a m n 0 = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  change (action Y j.len (changeOf A B a b)).f n 0 = 0
  rw [map_zero]

theorem prolong_along (a : i ⟶ j) (f : Entries X (stage B Y j)) :
    (fun m n => prolong X Y a m n (f m n)) ∈
      along (tensorActions B X) (tensorActions B Y) a := by
  rw [along_iff]
  intro r m n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  change (action Y j.len (changeOf A B a (r*b))).f n (f m n x) =
    (action Y j.len (changeOf A B a r)).f n
      ((action Y j.len (changeOf A B a b)).f n (f m n x))
  rw [map_mul, map_mul]
  rfl

theorem along_ext (a : i ⟶ j) {f g : Entries (stage B X i) (stage B Y j)}
    (hf : f ∈ along (tensorActions B X) (tensorActions B Y) a)
    (hg : g ∈ along (tensorActions B X) (tensorActions B Y) a)
    (eq : ∀ m n, gen B X i m ≫ f m n = gen B X i m ≫ g m n) : f = g := by
  funext m n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  have ef := congrArg (fun z => gen B X i m ≫ z) ((along_iff _ _ _ _).mp hf b m n)
  have eg := congrArg (fun z => gen B X i m ≫ z) ((along_iff _ _ _ _).mp hg b m n)
  simp only [← Category.assoc] at ef eg
  rw [eq] at ef
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ef.trans eg.symm)) x
  change f m n ((b * 1) ⊗ₜ[A] x) = g m n ((b * 1) ⊗ₜ[A] x) at h
  rw [mul_one] at h
  exact h

end
end GLCAmitsurBarPrism
