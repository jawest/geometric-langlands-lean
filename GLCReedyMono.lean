import GLCReedyCone
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
variable {A B C : Ch k} {i j : ℕ}
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)

open HomComplex
abbrev maps (A : Ch k) := (curry.obj (simplicialMapping (A := Mod k) k)).obj (op A)

theorem mono_maps (A : Ch k) (g : B ⟶ C) [Mono g] : Mono ((maps A).map g) := by
  have m (r : ℤ) : Function.Injective ((postcompose (R := k) (F := A) g).f r).hom := by
    intro x y e
    change (show Cochain A B r from x).comp (Cochain.ofHom g) (add_zero _) =
      (show Cochain A B r from y).comp (Cochain.ofHom g) (add_zero _) at e
    apply Cochain.ext
    intro i j h
    have hg : Mono (g.f j) := inferInstanceAs (Mono ((eval _ _ j).map g))
    have z := congrArg (fun c => Cochain.v c i j h) e
    dsimp only at z
    rw [Cochain.comp_v _ _ _ i j j h (add_zero j),Cochain.comp_v _ _ _ i j j h (add_zero j),
      Cochain.ofHom_v] at z
    exact (cancel_mono (g.f j)).mp z
  constructor
  intro Z a b h
  apply simplexRead_ext
  intro n x
  apply m
  have e := congrArg (fun u => ModuleCat.Hom.hom (NatTrans.app u (op ⦋n⦌)) x) h
  change ((a.app _ ≫ (FiberCone.push k A g).app _).hom x) =
    ((b.app _ ≫ (FiberCone.push k A g).app _).hom x) at e
  have eq := congrArg (simplexRead k A C n).hom e
  change ((a.app _ ≫ (FiberCone.push k A g).app _) ≫ simplexRead k A C n).hom x =
    ((b.app _ ≫ (FiberCone.push k A g).app _) ≫ simplexRead k A C n).hom x at eq
  rw [assoc,assoc,Mapping.read_push] at eq
  exact eq

abbrev diagram (A : Ch k) := spaces (transition f) A ⋙ forgetToSSet k

theorem cofibration (A : Ch k) (i : ℕ) :
    Mono ((diagram f A).map (homOfLE (Nat.le_succ i))) := by
  have m := mono_step f i
  have h := mono_maps A (transition f i)
  rw [diagram,spaces,Functor.comp_map,Functor.comp_map,Functor.ofSequence_map_homOfLE_succ]
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro t
  exact (mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective _).mp
    ((NatTrans.mono_iff_mono_app _).mp h t))

abbrev regular (A : Ch k) := direct (transition f) A

def erase (A : Ch k) : regular f A ⟶ direct f A :=
  colimMap (whiskerRight (projection f) (maps A))

def evaluate (A : Ch k) : regular f A ⟶ mappingModule k A (telescope f) :=
  colimit.desc (spaces (transition f) A) ((maps A).mapCocone (cocone f))

abbrev enter (A : Ch k) (i : ℕ) := colimit.ι (spaces (transition f) A) i

theorem enter_erase (A : Ch k) (i : ℕ) : enter f A i ≫ erase f A =
    (maps A).map (proj F i) ≫ colimit.ι (spaces f A) i :=
  ι_colimMap _ _

theorem enter_evaluate (A : Ch k) (i : ℕ) : enter f A i ≫ evaluate f A =
    (maps A).map (out f i) := colimit.ι_desc _ _

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
