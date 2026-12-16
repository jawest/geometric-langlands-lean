import GLCAffineCartierFraction

/-!
# Extending maps of sections from a downward closed open cover

The codomain is an arbitrary sheaf of modules. Choose the family of
all small subopens so that the gluing records every local value.
-/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
namespace GLCAffineCartier.Forms
open Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

variable {Z : Scheme.{u}} {M N : Z.Modules}

structure Patches (Z : Scheme.{u}) where
  small : Z.Opens → Prop
  down : ∀ {U V}, V ≤ U → small U → small V
  cover : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ small U

namespace Patches
variable (P : Patches Z)

abbrev Index (U : Z.Opens) := {V : Z.Opens // V ≤ U ∧ P.small V}

theorem covers (U : Z.Opens) : U ≤ ⨆ i : P.Index U, i.val := by
  intro z hz
  obtain ⟨V, hv, hs⟩ := P.cover z
  exact Opens.mem_iSup.mpr ⟨⟨U ⊓ V, inf_le_left, P.down inf_le_right hs⟩, hz, hv⟩

theorem detect {U : Z.Opens} {x y : Sec N U}
    (h : ∀ (V : Z.Opens) (i : V ⟶ U), P.small V → N.val.map i.op x = N.val.map i.op y) :
    x = y :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj N)
    (fun i : P.Index U => i.val) U (fun i => homOfLE i.2.1) (P.covers U) x y
    (fun i => h _ _ i.2.2)

theorem twice {U V W : Z.Opens} (f : V ⟶ U) (g : W ⟶ V) (x : Sec N U) :
    N.val.map g.op (N.val.map f.op x) = N.val.map (g ≫ f).op x :=
  (CategoryTheory.congr_fun (N.val.map_comp f.op g.op) x).symm

variable (L : ∀ U, P.small U → Sec M U →ₗ[Γ(Z, U)] Sec N U)
  (nat : ∀ {U V} (i : V ⟶ U) (hu : P.small U) (hv : P.small V) (x : Sec M U),
    N.val.map i.op (L U hu x) = L V hv (M.val.map i.op x))

include nat in
private theorem assemble (U : Z.Opens) (x : Sec M U) :
    ∃ y : Sec N U, ∀ (V : Z.Opens) (i : V ⟶ U) (hv : P.small V),
      N.val.map i.op y = L V hv (M.val.map i.op x) := by
  let V := fun i : P.Index U => i.val
  let ι : ∀ i, V i ⟶ U := fun i => homOfLE i.2.1
  let t := fun i => L (V i) i.2.2 (M.val.map (ι i).op x)
  have h : TopCat.Presheaf.IsCompatible ((SheafOfModules.toSheaf _).obj N).val V t := by
    intro i j
    let a : V i ⊓ V j ⟶ V i := homOfLE inf_le_left
    let b : V i ⊓ V j ⟶ V j := homOfLE inf_le_right
    have hu : P.small (V i ⊓ V j) := P.down inf_le_left i.2.2
    change N.val.map a.op (t i) = N.val.map b.op (t j)
    unfold t
    rw [nat a _ hu, nat b _ hu, twice, twice]
    rfl
  obtain ⟨y, hy, _⟩ := TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf _).obj N)
    V U ι (P.covers U) t h
  exact ⟨y, fun W i hw => hy ⟨W, leOfHom i, hw⟩⟩

def extend (U : Z.Opens) (x : Sec M U) := (P.assemble L nat U x).choose

theorem restrict {U V : Z.Opens} (i : V ⟶ U) (hv : P.small V) (x : Sec M U) :
    N.val.map i.op (P.extend L nat U x) = L V hv (M.val.map i.op x) :=
  (P.assemble L nat U x).choose_spec V i hv

theorem natural {U V : Z.Opens} (i : V ⟶ U) (x : Sec M U) :
    N.val.map i.op (P.extend L nat U x) = P.extend L nat V (M.val.map i.op x) := by
  apply P.detect (N := N) (U := V)
  intro W j hw
  rw [twice, restrict _ _ _ _ hw, restrict _ _ _ _ hw, twice]

def linear (U : Z.Opens) : Sec M U →ₗ[Γ(Z, U)] Sec N U where
  toFun := P.extend L nat U
  map_add' x y := by
    apply P.detect
    intro V i hv
    rw [map_add, restrict _ _ _ _ hv, restrict _ _ _ _ hv, restrict _ _ _ _ hv,
      map_add, map_add]
  map_smul' a x := by
    change P.extend L nat U (a • x) = a • P.extend L nat U x
    apply P.detect
    intro V i hv
    rw [restrict _ _ _ _ hv, M.val.map_smul, N.val.map_smul, restrict _ _ _ _ hv]
    exact (L V hv).map_smul _ _

def morphism : M ⟶ N where
  val := {
    app := fun U => ModuleCat.ofHom (P.linear L nat U.unop)
    naturality := by
      rintro ⟨U⟩ ⟨V⟩ i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact fun x => (P.natural L nat i.unop x).symm }

theorem on_patch (U : Z.Opens) (hu : P.small U) (x : Sec M U) :
    (P.morphism L nat).val.app (op U) x = L U hu x := by
  have h := P.restrict L nat (𝟙 U) hu x
  rw [show (𝟙 U).op = 𝟙 (op U) from rfl, M.val.map_id, N.val.map_id] at h
  exact h

end Patches
end
end GLCAffineCartier.Forms
