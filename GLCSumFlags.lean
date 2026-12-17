import GLCSumIso
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)

def unite (z : ∀ j, Family (sHom (F j) T) n) : Family (sHom (total F) T) n where
  maps i := merge F T (fun j => (z j).maps i)
  prepend i j t b c := by
    apply detect F T (t := t)
    intro l
    rw [merge_pre,merge_pre,(z l).prepend]

theorem unite_proj (z : ∀ j, Family (sHom (F j) T) n) (j : J) :
    (flagsMap (pre (inj F j) T)).app (op ⦋n⦌) (unite F T z) = z j := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext t b
  exact merge_pre F T (fun l => (z l).maps i) b j

theorem unite_unique (x y : Family (sHom (total F) T) n)
    (h : ∀ j, (flagsMap (pre (inj F j) T)).app (op ⦋n⦌) x =
      (flagsMap (pre (inj F j) T)).app (op ⦋n⦌) y) : x = y := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext t b
  apply detect F T (t := t)
  intro j
  exact congrArg (fun z : Family (sHom (F j) T) n => (z.maps i).app t b) (h j)

abbrev project (j : J) := rightRestrict k T (inj F j)

theorem project_read (j : J) (x : (Right.hom (total F) T) _⦋n⦌) :
    Right.read (X := F j) (Y := T) ((project F T j).app _ x) =
      (flagsMap (pre (inj F j) T)).app (op ⦋n⦌) (Right.read (X := total F) (Y := T) x) :=
  Right.read_write _

theorem right_unique (x y : (rightMaps k T (total F)).obj t)
    (h : ∀ j, (project F T j).app t x = (project F T j).app t y) : x = y := by
  have e : Right.read (n := t.unop.len) (X := total F) (Y := T) x =
      Right.read (n := t.unop.len) (X := total F) (Y := T) y := by
    apply unite_unique
    intro j
    rw [← project_read,← project_read]
    exact congrArg (Right.read (X := F j) (Y := T) (n := t.unop.len)) (h j)
  exact (Right.write_read (n := t.unop.len) (X := total F) (Y := T) x).symm.trans
    ((congrArg Right.write e).trans (Right.write_read _))

def collect (z : ∀ j, (rightMaps k T (F j)).obj t) : (rightMaps k T (total F)).obj t :=
  Right.write (unite F T (fun j => Right.read (X := F j) (Y := T) (n := t.unop.len) (z j)))

theorem collect_project (z : ∀ j, (rightMaps k T (F j)).obj t) (j : J) :
    (project F T j).app t (collect F T z) = z j := by
  change Right.write ((flagsMap (pre (inj F j) T)).app t
    (Right.read (X := total F) (Y := T) (n := t.unop.len) (collect F T z))) = _
  unfold collect
  rw [Right.read_write]
  exact (congrArg (Right.write (X := F j) (Y := T))
    (unite_proj F T (n := t.unop.len) _ j)).trans (Right.write_read _)

end GLCFoundations.FieldStages.Weights.Sums
