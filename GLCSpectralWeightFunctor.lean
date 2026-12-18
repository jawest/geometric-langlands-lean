import GLCSpectralWeightRealize

/-! # Strict maps correspond to arbitrary families of weightwise dg maps -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}
open scoped TensorProduct DirectSum
open LaurentPolynomial
variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable {X Y Z : Family k} {A : Coacted k}

theorem get_put (X : Family k) (d : ℤ) (x : (X d).V) :
    (get X d).val ((put X d).val x) = x := by
  change enter (spread X) ⟨d⟩ x ⟨d⟩ = _
  rw [enter,DirectSum.lof_eq_of,DirectSum.of_eq_same]

theorem realization_ext {f g : realize X ⟶ A} (h : ∀ i x,
    f.val.val ((put X i).val x) = g.val.val ((put X i).val x)) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  induction x using by_put X with
  | z => simp
  | a _ _ p q => rw [map_add,map_add,p,q]
  | t i y => exact h i y

def assemble (f : ∀ d, X d ⟶ A.base)
    (h : ∀ d x, A.ρ ((f d).val x) = (f d).val x ⊗ₜ[k] T d) : realize X ⟶ A := by
  let g := dgDesc (spread X) (fun j => f j.down)
  refine ⟨g,tag_linear X (A := A.base) A.ρ g.val ?_⟩
  intro d y
  have e : g.val ((put X d).val y) = (f d).val y :=
    DFunLike.congr_fun (congrArg Subtype.val (dg_fac (spread X) (fun j => f j.down) ⟨d⟩)) y
  rw [e,h]

theorem assemble_put (f : ∀ d, X d ⟶ A.base)
    (h : ∀ d x, A.ρ ((f d).val x) = (f d).val x ⊗ₜ[k] T d) (d : ℤ) (x : (X d).V) :
    (assemble (A := A) f h).val.val ((put X d).val x) = (f d).val x :=
  DFunLike.congr_fun (congrArg Subtype.val (dg_fac (spread X) (fun j => f j.down) ⟨d⟩)) x

def realizeMap (f : X ⟶ Y) : realize X ⟶ realize Y :=
  assemble (X := X) (fun d => f d ≫ put Y d) (fun d x => tag_put Y d ((f d).val x))

theorem map_put (f : X ⟶ Y) (d : ℤ) (x : (X d).V) :
    (realizeMap f).val.val ((put X d).val x) = (put Y d).val ((f d).val x) :=
  assemble_put (X := X) (A := realize Y) (fun j => f j ≫ put Y j) _ d x

def recoverMap (f : realize X ⟶ realize Y) : X ⟶ Y :=
  fun d => put X d ≫ f.val ≫ get Y d

theorem recover_map (f : X ⟶ Y) : recoverMap (realizeMap f) = f := by
  funext d
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  change (get Y d).val ((realizeMap f).val.val ((put X d).val y)) = _
  rw [map_put,get_put]

theorem map_recover (f : realize X ⟶ realize Y) : realizeMap (recoverMap f) = f := by
  apply realization_ext
  intro d x
  rw [map_put]
  have h := f.property ((put X d).val x)
  change tag Y _ = f.val.val.rTensor (L k) (tag X _) at h
  rw [tag_put,LinearMap.rTensor_tmul] at h
  change (put Y d).val ((get Y d).val (f.val.val _)) = _
  rw [← extract_tag,h,extract_T,if_pos rfl]

def pack (k : Type u) [Field k] : Family k ⥤ Coacted k where
  obj := realize
  map := realizeMap
  map_id X := by
    apply realization_ext
    intro d x
    rw [map_put]
    rfl
  map_comp {X Y Z} f g := by
    apply realization_ext
    intro d x
    change _ = (realizeMap g).val.val ((realizeMap f).val.val ((put X d).val x))
    rw [map_put,map_put,map_put]
    rfl

instance pack_full (k : Type u) [Field k] : (pack k).Full where
  map_surjective f := ⟨recoverMap f,map_recover f⟩

instance pack_faithful (k : Type u) [Field k] : (pack k).Faithful where
  map_injective {X Y f g} h := (recover_map f).symm.trans
    ((congrArg (recoverMap (X := X) (Y := Y)) h).trans (recover_map g))

end
end GLCSpectral.Weight
