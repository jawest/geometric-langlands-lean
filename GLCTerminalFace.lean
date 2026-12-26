import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-! The finite category of restrictions to faces containing the last vertex. -/
open CategoryTheory CategoryTheory.Category Simplicial
set_option warningAsError true
namespace GLCFoundations.FilteredField.CoherentThree.Slice.Moving

def endpoint (p : ℕ) : ⦋0⦌ ⟶ ⦋p⦌ := SimplexCategory.const _ _ (Fin.last p)

structure Marked (p : ℕ) where
  size : Fin (p+1)
  emb : ⦋size.val⦌ ⟶ ⦋p⦌
  mono : Mono emb
  tip : endpoint size.val ≫ emb = endpoint p

namespace Marked
variable {p : ℕ}
attribute [instance] mono

def code (a : Marked p) : Σ n : Fin (p+1), Fin (n.val+1) → Fin (p+1) :=
  ⟨a.size,a.emb.toOrderHom⟩

theorem finite (p : ℕ) : Finite (Marked p) := by
  apply Finite.of_injective code
  rintro ⟨i,f,hf,ef⟩ ⟨j,g,hg,eg⟩ h
  obtain ⟨rfl,h⟩ := Sigma.mk.inj h
  have eq : f = g := SimplexCategory.Hom.ext _ _ (DFunLike.ext' (eq_of_heq h))
  subst g
  rfl

attribute [instance] finite

structure Sub (a b : Marked p) where
  arrow : ⦋b.size.val⦌ ⟶ ⦋a.size.val⦌
  comm : arrow ≫ a.emb = b.emb

instance uniqueSub (a b : Marked p) : Subsingleton (Sub a b) where
  allEq := by
    rintro ⟨f,hf⟩ ⟨g,hg⟩
    have h := (cancel_mono a.emb).mp (hf.trans hg.symm)
    subst g
    rfl

instance category : SmallCategory (Marked p) where
  Hom := Sub
  id a := ⟨𝟙 _,id_comp a.emb⟩
  comp f g := ⟨g.arrow ≫ f.arrow,by rw [assoc,f.comm,g.comm]⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance thin (a b : Marked p) : Subsingleton (a ⟶ b) := uniqueSub a b

def inclusion {a b : Marked p} (f : a ⟶ b) : ⦋b.size.val⦌ ⟶ ⦋a.size.val⦌ :=
  Sub.arrow f

theorem square {a b : Marked p} (f : a ⟶ b) :
    inclusion f ≫ a.emb = b.emb := Sub.comm f

theorem last {a b : Marked p} (f : a ⟶ b) :
    endpoint b.size.val ≫ inclusion f = endpoint a.size.val := by
  apply (cancel_mono a.emb).mp
  rw [assoc,square,b.tip,a.tip]

def point (p : ℕ) : Marked p :=
  ⟨0,endpoint p,SimplexCategory.mono_iff_injective.mpr
    (fun _ _ _ => @Subsingleton.elim (Fin 1) _ _ _),rfl⟩

def toPoint (a : Marked p) : a ⟶ point p := ⟨endpoint a.size.val,a.tip⟩

end Marked
end GLCFoundations.FilteredField.CoherentThree.Slice.Moving
