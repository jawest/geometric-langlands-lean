import GLCEnvelopeSplit
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {X Y A : Ch k}

abbrev Bi (X : Ch k) (i : ℤ) := ↥(Basis.ofVectorSpaceIndex k (U X i))
abbrev Label (X : Ch k) := Σ i, FieldStages.index X i ⊕ Bi X i
abbrev bU (X : Ch k) (i : ℤ) : Basis (Bi X i) k (U X i) :=
  Basis.ofVectorSpace k _
abbrev bH (X : Ch k) (i : ℤ) := FieldStages.basis X i

def point (X : Ch k) (i : ℤ) : FieldStages.index X i ⊕ Bi X i → X.X i
  | .inl j => unitH X i (bH X i j)
  | .inr j => (bU X i j).val

def vector (a : Label X) : VectorAt X := ⟨a.1,point X a.1 a.2⟩

def line (a : Label X) (i : ℤ) : H X i →ₗ[k] H X i :=
  (bH X i).constr k (fun j => if a = ⟨i,.inl j⟩ then bH X i j else 0)

def disk (a : Label X) (i : ℤ) : U X i →ₗ[k] U X i :=
  (bU X i).constr k (fun j => if a = ⟨i,.inr j⟩ then bU X i j else 0)

def trim (a : Label X) (i : ℤ) : Block X i →ₗ[k] Block X i :=
  (line a i).prodMap ((disk a i).prodMap (disk a (i-1)))

def act (a : Label X) (i : ℤ) : X.X i →ₗ[k] X.X i :=
  (combine X i).comp ((trim a i).comp (decompose X i).toLinearMap)

theorem act_combine (a : Label X) (i : ℤ) (v : Block X i) :
    act a i (combine X i v) = combine X i (trim a i v) := by
  change combine X i (trim a i ((decompose X i) ((decompose X i).symm v))) = _
  rw [LinearEquiv.apply_symm_apply]

theorem act_boundary (a : Label X) {i j : ℤ} (h : i + 1 = j) (b : U X i) :
    act a j ((X.d i j).hom b.val) = (X.d i j).hom (disk a i b).val := by
  obtain rfl : i = j-1 := by omega
  have r (w : U X (j-1)) : combine X j (0,0,w) = (X.d (j-1) j).hom w.val := by
    change unitH X j 0 + (0 + (X.d (j-1) j).hom w.val) = _
    rw [map_zero,zero_add,zero_add]
  rw [← r,act_combine,← r]
  change combine X j (line a j 0,disk a j 0,disk a (j-1) b) = _
  rw [map_zero,map_zero]

def select (a : Label X) : X ⟶ X where
  f i := ModuleCat.ofHom (act a i)
  comm' i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := surjective X i x
    change (X.d i j).hom (act a i (combine X i v)) = act a j ((X.d i j).hom (combine X i v))
    rw [act_combine,d_combine,d_combine,act_boundary a h]
    rfl

theorem select_on (a b : Label X) :
    ((select a).f (vector b).1).hom (vector b).2 =
      if a = b then (vector b).2 else 0 := by
  rcases b with ⟨i,j|j⟩
  · have r (w : H X i) : combine X i (w,0,0) = unitH X i w := by
      change _ + ((0 : X.X i) + (X.d (i-1) i).hom 0) = _
      rw [map_zero,zero_add,add_zero]; rfl
    change act a i (unitH X i (bH X i j)) = if a = ⟨i,.inl j⟩ then unitH X i (bH X i j) else 0
    rw [← r,act_combine]
    change combine X i (line a i (bH X i j),disk a i 0,disk a (i-1) 0) = _
    rw [line,Basis.constr_basis,map_zero,map_zero,r]
    split
    · exact (r _).symm
    exact map_zero _
  have r (w : U X i) : combine X i (0,w,0) = w.val := by
    change unitH X i 0 + (w.val + (X.d (i-1) i).hom 0) = _
    rw [map_zero,map_zero,zero_add,add_zero]
  change act a i (bU X i j).val = if a = ⟨i,.inr j⟩ then (bU X i j).val else 0
  rw [← r,act_combine]
  change combine X i (line a i 0,disk a i (bU X i j),disk a (i-1) 0) = _
  rw [disk,Basis.constr_basis,map_zero,map_zero,r]
  split <;> simp [r]

end GLCFoundations.FiniteSubcomplex.Envelope
