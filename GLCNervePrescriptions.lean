import GLCNerveExtraction

/-!
# Compatible prescriptions on the long Hom

Lower faces are read directly from the horn. Upper faces use enriched
composition on two proper intervals. On two different upper faces one
can split at both interior vertices, so agreement follows from enriched
associativity.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
open scoped MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Assembly.Horn
open Corner
variable {C : Type v} [Category.{u} C] [SimplicialCategory C] {n : ℕ}
  {x y z w : W.{u} n} {m : SimplexCategoryᵒᵖ}

private theorem mem_left (a : (paths x y).obj m) (b : (paths y z).obj m)
    (l : Fin (m.unop.len + 1)) (i : W.{u} n) :
    i ∈ (a.obj l).I ↔ i ∈ ((union a b).obj l).I ∧ i ≤ y := by
  refine ⟨fun h => ⟨Or.inl h,(a.obj l).le_right _ h⟩, ?_⟩
  rintro ⟨h,h'⟩
  rcases h with ha|hb
  · exact ha
  · have he : i = y := le_antisymm h' ((b.obj l).left_le _ hb)
    subst i
    exact (a.obj l).right

private theorem mem_right (a : (paths x y).obj m) (b : (paths y z).obj m)
    (l : Fin (m.unop.len + 1)) (i : W.{u} n) :
    i ∈ (b.obj l).I ↔ i ∈ ((union a b).obj l).I ∧ y ≤ i := by
  refine ⟨fun h => ⟨Or.inr h,(b.obj l).left_le _ h⟩, ?_⟩
  rintro ⟨h,h'⟩
  rcases h with ha|hb
  · have he : i = y := le_antisymm ((a.obj l).le_right _ ha) h'
    subst i
    exact (b.obj l).left
  · exact hb

theorem split_unique {a c : (paths x y).obj m} {b d : (paths y z).obj m}
    (h : union a b = union c d) : a = c ∧ b = d := by
  constructor
  · refine CategoryTheory.Functor.ext (fun l => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    apply SimplicialThickening.hom_ext
    intro i
    exact (mem_left a b l i).trans (by rw [h]; exact (mem_left c d l i).symm)
  · refine CategoryTheory.Functor.ext (fun l => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    apply SimplicialThickening.hom_ext
    intro i
    exact (mem_right a b l i).trans (by rw [h]; exact (mem_right c d l i).symm)

private theorem union_assoc (a : (paths x y).obj m) (b : (paths y z).obj m)
    (c : (paths z w).obj m) : union (union a b) c = union a (union b c) :=
  congrFun (NatTrans.congr_app (e_assoc SSet (pt x) (pt y) (pt z) (pt w)) m) (a,b,c)

variable (P : Horn C n)

private theorem mul_assoc (a : (P.target x y).obj m) (b : (P.target y z).obj m)
    (c : (P.target z w).obj m) : P.mul (P.mul a b) c = P.mul a (P.mul b c) :=
  congrFun (NatTrans.congr_app (e_assoc SSet (P.obj x) (P.obj y) (P.obj z) (P.obj w)) m)
    (a,b,c)

abbrev Mid (n : ℕ) := interior.{u} (n+2)

private theorem leftProper (i : Mid.{u} n) : Proper (lo n) i.val :=
  .inr i.property.2.ne

private theorem rightProper (i : Mid.{u} n) : Proper i.val (hi n) :=
  .inl i.property.1.ne'

def via (i : Mid.{u} n) :
    paths (lo n) i.val ⊗ paths i.val (hi n) ⟶ P.target (lo n) (hi n) :=
  (P.short (leftProper i) ⊗ P.short (rightProper i)) ≫
    sHomComp (P.obj (lo n)) (P.obj i.val) (P.obj (hi n))

private theorem via_eq (i : Mid.{u} n) (a : (paths (lo n) i.val).obj m)
    (b : (paths i.val (hi n)).obj m) :
    (P.via i).app m (a,b) =
      P.mul (P.read a (P.known_of_proper (leftProper i) a))
        (P.read b (P.known_of_proper (rightProper i) b)) := rfl

private theorem via_lt {i j : Mid.{u} n} (hij : i < j)
    (a : (paths (lo n) i.val).obj m) (b : (paths i.val (hi n)).obj m)
    (c : (paths (lo n) j.val).obj m) (d : (paths j.val (hi n)).obj m)
    (he : union a b = union c d) :
    (P.via i).app m (a,b) = (P.via j).app m (c,d) := by
  have hj (l) : j.val ∈ (b.obj l).I := by
    apply (mem_right a b l j.val).mpr
    rw [he]
    exact ⟨Or.inl (c.obj l).right,hij.le⟩
  let r : Set.Ioo i.val (hi n) := ⟨j.val,hij,j.property.2⟩
  obtain ⟨u,v,h⟩ := (upper r m b).mp hj
  change union (y := j.val) u v = b at h
  subst b
  rw [← union_assoc] at he
  obtain ⟨rfl,rfl⟩ := split_unique he
  have hu := P.known_of_proper (x := i.val) (y := j.val) (.inl i.property.1.ne') u
  have ha := P.known_of_proper (leftProper i) a
  have hv := P.known_of_proper (rightProper j) v
  rw [P.via_eq, P.via_eq, P.read_comp u v hu hv, P.read_comp a u ha hu, P.mul_assoc]

theorem via_overlap (i j : Mid.{u} n)
    (a : (paths (lo n) i.val).obj m) (b : (paths i.val (hi n)).obj m)
    (c : (paths (lo n) j.val).obj m) (d : (paths j.val (hi n)).obj m)
    (he : union a b = union c d) :
    (P.via i).app m (a,b) = (P.via j).app m (c,d) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact P.via_lt h a b c d he
  · obtain ⟨rfl,rfl⟩ := split_unique he
    rfl
  · exact (P.via_lt h c d a b he.symm).symm

theorem known_skip (j : {j : Mid.{u} n // j ≠ P.k}) (a : (long.{u} (n+1)).obj m) :
    P.Known ((skip j.val).app m a) :=
  (P.known_iff _).mpr ⟨j.val.val,fun e => j.property (Subtype.ext e),
    (skip_range j.val m _).mpr ⟨a,rfl⟩⟩

/-- A retained lower face of the cube, read through the actual coface. -/
def lowerMap (j : {j : Mid.{u} n // j ≠ P.k}) :
    long (n+1) ⟶ P.target (lo n) (hi n) where
  app _ a := P.read _ (P.known_skip j a)
  naturality := by
    intro m l θ
    funext a
    have eq := congrFun ((skip j.val).naturality θ) a
    have aux (b : (long.{u} (n+2)).obj l) (hb : P.Known b)
        (h : b = (long (n+2)).map θ ((skip j.val).app m a)) :
        P.read _ hb = (P.target (lo n) (hi n)).map θ (P.read _ (P.known_skip j a)) := by
      subst b
      exact P.read_map θ _ _ hb
    exact aux _ (P.known_skip j ((long (n+1)).map θ a)) eq

/-- The horn itself prescribes every retained face of the long Hom. -/
def prescription : ∀ i : Face P.k, source i ⟶ P.target (lo n) (hi n)
  | .inl i => P.via i
  | .inr j => P.lowerMap j

theorem prescribed_known (i : Face P.k) (a : (source i).obj m)
    (h : P.Known ((faceMap i).app m a)) :
    (P.prescription i).app m a = P.read _ h := by
  cases i with
  | inl j =>
    exact (P.read_comp a.1 a.2 (P.known_of_proper (leftProper j) _)
      (P.known_of_proper (rightProper j) _) h).symm
  | inr j => rfl

private theorem mixed (i : Face P.k) (j : {j : Mid.{u} n // j ≠ P.k})
    (a : (source i).obj m) (b : (long.{u} (n+1)).obj m)
    (he : (faceMap i).app m a = (skip j.val).app m b) :
    (P.prescription i).app m a = (P.lowerMap j).app m b := by
  have hb := P.known_skip j b
  have ha : P.Known ((faceMap i).app m a) := he.symm ▸ hb
  rw [P.prescribed_known i a ha]
  exact congrArg (fun z : {z : (long.{u} (n+2)).obj m // P.Known z} => P.read _ z.property)
    (show (⟨_,ha⟩ : {z : (long.{u} (n+2)).obj m // P.Known z}) = ⟨_,hb⟩ from Subtype.ext he)

/-- All pairs of face maps agree on every common flag. -/
theorem agree : Agree P.prescription := by
  intro i j m a b he
  cases j with
  | inr j => exact P.mixed i j a b he
  | inl j =>
    cases i with
    | inr i => exact (P.mixed (.inl j) i b a he.symm).symm
    | inl i => exact P.via_overlap i j a.1 a.2 b.1 b.2 he

abbrev FullMap := long (n+2) ⟶ P.target (lo n) (hi n)

def Extends (g : P.FullMap) : Prop := ∀ i : Face P.k, faceMap i ≫ g = P.prescription i

/-- This is the only Kan lift needed after extracting the horn data. -/
theorem extend_long [SSet.KanComplex (P.target (lo n) (hi n))] :
    ∃ g : P.FullMap, P.Extends g :=
  Corner.fill P.prescription P.agree

theorem long_known (g : P.FullMap) (hg : P.Extends g)
    (a : (long.{u} (n+2)).obj m) (ha : P.Known a) :
    g.app m a = P.read a ha := by
  obtain ⟨j,hj,hm⟩ := (P.known_iff a).mp ha
  have h₀ : lo n ≠ j := fun e => hm 0 (e ▸ (a.obj 0).left)
  have h₁ : j ≠ hi n := fun e => hm 0 (e.symm ▸ (a.obj 0).right)
  let i : Mid.{u} n := ⟨j,lt_of_le_of_ne (show 0 ≤ j.down from Fin.zero_le _) h₀,
    lt_of_le_of_ne (show j.down ≤ Fin.last _ from Fin.le_last _) h₁⟩
  obtain ⟨b,rfl⟩ := (skip_range i m a).mp hm
  exact congrFun (NatTrans.congr_app (hg (.inr ⟨i,fun e => hj (congrArg Subtype.val e)⟩)) m) b

end GLCFoundations.CoherentNerve.Assembly.Horn
