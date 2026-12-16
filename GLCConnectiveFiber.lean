import GLCMappingChainsComp
import GLCDgSourceCone

/-!
# Connective chains of a homotopy fiber

For a cochain map p the complex is the good truncation of Cone(p)[-1].
In degree i before truncation the coordinates are (a, h) with h the
*negative* of the second cone projection. The differential is (da, pa - dh).
-/

open CategoryTheory CategoryTheory.Limits Preadditive ComplexShape HomologicalComplex
open CochainComplex
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.ConnectiveFiber
open TruncatedHom
variable {R : Type u} [CommRing R]
variable {A B : CochainComplex (ModuleCat.{u} R) ℤ} (p : A ⟶ B)

abbrev tr := embeddingDownNat.truncLE'Functor (ModuleCat.{u} R)
abbrev raw := (mappingCone p)⟦(-1 : ℤ)⟧
abbrev fiber := (tr (R := R)).obj (raw p)

theorem read_map (i : ℕ) :
    (tr.map p).f i ≫ read B i = read A i ≫ p.f (-(i : ℤ)) := by
  cases i with
  | zero =>
    have hb : embeddingDownNat.BoundaryLE 0 :=
      embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
        (by intro i; change -(i : ℤ) ≠ 1; omega)
    change (truncLE'Map p embeddingDownNat).f 0 ≫ _ = _
    rw [truncLE'Map_f_eq_cyclesMap p embeddingDownNat hb (i' := 0) rfl]
    let z := B.truncLE'XIsoCycles embeddingDownNat (i' := 0) rfl hb
    change (_ ≫ cyclesMap p 0 ≫ z.inv) ≫ z.hom ≫ B.iCycles 0 = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, cyclesMap_i]
    exact (Category.assoc _ _ _).symm
  | succ i =>
    have hi := embeddingDownNat.not_boundaryLE_prev
      (show (down ℕ).Rel (i + 1) i from rfl)
    change (truncLE'Map p embeddingDownNat).f _ ≫ _ = _
    rw [truncLE'Map_f_eq p embeddingDownNat hi (i' := -((i + 1 : ℕ) : ℤ)) rfl]
    change (_ ≫ p.f _ ≫ (atSucc B i).inv) ≫ (atSucc B i).hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

/-- First projection of the shifted cone. -/
def proj : raw p ⟶ A where
  f i := (mappingCone.fst p).1.v (i + -1) i (by omega)
  comm' := by
    intro i j h
    change i + 1 = j at h
    change _ = ((-1 : ℤ).negOnePow • (mappingCone p).d (i + -1) (j + -1)) ≫ _
    rw [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, neg_comp,
      mappingCone.d_fst_v p _ _ _ (by omega) (by omega)]
    have e : j + -1 = i := by omega
    rw [neg_neg]
    suffices ∀ m : ℤ, ∀ em : m = i, (mappingCone.fst p).1.v (i + -1) i (by omega) ≫ A.d i j =
        (mappingCone.fst p).1.v (i + -1) m (by omega) ≫ A.d m j from this _ e
    rintro _ rfl
    rfl

/-- The nullhomotopy coordinate, including the sign from shifting. -/
def hcoord (i j : ℤ) (h : i + -1 = j) : (raw p).X i ⟶ B.X j :=
  -(mappingCone.snd p).v (i + -1) j (by omega)

theorem d_hcoord (i j k : ℤ) (h : i + 1 = j) (e : i + -1 = k) :
    (raw p).d i j ≫ hcoord p j i (by omega) =
      (proj p).f i ≫ p.f i - hcoord p i k e ≫ B.d k i := by
  subst k
  change ((-1 : ℤ).negOnePow • (mappingCone p).d (i + -1) (j + -1)) ≫ _ = _
  unfold hcoord
  dsimp only [proj]
  rw [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, neg_comp,
    comp_neg, neg_neg, neg_comp, sub_neg_eq_add]
  have e : j + -1 = i := by omega
  suffices ∀ m : ℤ, ∀ em : m = i,
      (mappingCone p).d (i + -1) m ≫ (mappingCone.snd p).v m i (by omega) =
      (mappingCone.fst p).1.v (i + -1) i (by omega) ≫ p.f i +
      (mappingCone.snd p).v (i + -1) (i + -1) (add_zero _) ≫ B.d (i + -1) i from this _ e
  rintro _ rfl
  exact mappingCone.d_snd_v p _ _ (by omega)

theorem coord_ext {i j : ℤ} (e : i + -1 = j) {U : ModuleCat.{u} R}
    {a b : U ⟶ (raw p).X i} (ha : a ≫ (proj p).f i = b ≫ (proj p).f i)
    (hb : a ≫ hcoord p i j e = b ≫ hcoord p i j e) : a = b := by
  subst j
  apply mappingCone.ext_to p (i + -1) i (by omega) ha
  simpa only [hcoord, comp_neg, neg_inj] using hb

def pair {i j : ℤ} (e : i + -1 = j) {U : ModuleCat.{u} R}
    (a : U ⟶ A.X i) (h : U ⟶ B.X j) : U ⟶ (raw p).X i :=
  a ≫ (mappingCone.inl p).v i (i + -1) rfl -
    h ≫ (mappingCone.inr p).f j ≫ eqToHom (congrArg (mappingCone p).X e.symm)

@[reassoc]
theorem pair_proj {i j : ℤ} (e : i + -1 = j) {U : ModuleCat.{u} R}
    (a : U ⟶ A.X i) (h : U ⟶ B.X j) : pair p e a h ≫ (proj p).f i = a := by
  subst j
  simp [pair, proj, sub_comp]

@[reassoc]
theorem pair_hcoord {i j : ℤ} (e : i + -1 = j) {U : ModuleCat.{u} R}
    (a : U ⟶ A.X i) (h : U ⟶ B.X j) : pair p e a h ≫ hcoord p i j e = h := by
  subst j
  simp [pair, hcoord, sub_comp]

theorem tr_d (C : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℕ) :
    (tr.obj C).d (i + 1) i ≫ read C i =
      read C (i + 1) ≫ C.d (-((i + 1 : ℕ) : ℤ)) (-(i : ℤ)) := read_d C i

abbrev projection := tr.map (proj p)

def path (i : ℕ) : (fiber p).X i ⟶ (tr.obj B).X (i + 1) :=
  read (raw p) i ≫ hcoord p (-(i : ℤ)) (-((i + 1 : ℕ) : ℤ)) (by omega) ≫ (atSucc B i).inv

@[reassoc]
theorem path_read (i : ℕ) :
    path p i ≫ read B (i + 1) =
      read (raw p) i ≫ hcoord p (-(i : ℤ)) (-((i + 1 : ℕ) : ℤ)) (by omega) := by
  rw [path, TruncatedHom.read, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem path_zero :
    (projection p ≫ tr.map p).f 0 = path p 0 ≫ (tr.obj B).d 1 0 := by
  apply (cancel_mono (read B 0)).mp
  rw [comp_f, Category.assoc, read_map p, ← Category.assoc, projection, read_map (proj p),
    Category.assoc (path p 0), tr_d B 0, ← Category.assoc (path p 0), path_read, Category.assoc,
    Category.assoc (TruncatedHom.read (raw p) 0) (hcoord p _ _ _)]
  have e := congrArg (fun t => read (raw p) 0 ≫ t) (d_hcoord p 0 1 (-1) rfl rfl)
  dsimp only at e
  rw [← Category.assoc, read_closed, zero_comp, comp_sub] at e
  exact sub_eq_zero.mp e.symm

theorem path_succ (i : ℕ) :
    (projection p ≫ tr.map p).f (i + 1) =
      (fiber p).d (i + 1) i ≫ path p i + path p (i + 1) ≫ (tr.obj B).d (i + 2) (i + 1) := by
  apply (cancel_mono (read B (i + 1))).mp
  rw [comp_f, Category.assoc, read_map p, ← Category.assoc, projection, read_map (proj p),
    add_comp, Category.assoc ((fiber p).d _ _), path_read, ← Category.assoc ((fiber p).d _ _),
    tr_d (raw p) i, Category.assoc (TruncatedHom.read (raw p) _) ((raw p).d _ _),
    d_hcoord p (-((i + 1 : ℕ) : ℤ)) (-(i : ℤ)) (-((i + 2 : ℕ) : ℤ)) (by omega) (by omega),
    Category.assoc (path p _), tr_d B (i + 1), ← Category.assoc (path p _), path_read,
    Category.assoc (TruncatedHom.read (raw p) (i + 1)) (hcoord p _ _ _), comp_sub, sub_add_cancel]
  exact Category.assoc _ _ _

def null : Homotopy (projection p ≫ tr.map p) 0 where
  hom i j := if e : i + 1 = j then path p i ≫ eqToHom (congrArg (tr.obj B).X e) else 0
  zero i j h := dif_neg h
  comm := by
    intro i
    rw [Homotopy.prevD_chainComplex, zero_f, add_zero]
    cases i with
    | zero => rw [Homotopy.dNext_zero_chainComplex, zero_add]; simpa using path_zero p
    | succ i => rw [Homotopy.dNext_succ_chainComplex]; simpa using path_succ p i

theorem null_hom (i : ℕ) : (null p).hom i (i + 1) = path p i := by simp [null]

section Lifting
variable {D : ChainComplex (ModuleCat.{u} R) ℕ} (f : D ⟶ tr.obj A) (h : Homotopy (f ≫ tr.map p) 0)

private def data (n : ℕ) : D.X n ⟶ (raw p).X (-(n : ℤ)) :=
  pair p (show -(n : ℤ) + -1 = -((n + 1 : ℕ) : ℤ) by omega)
    (f.f n ≫ read A n) (h.hom n (n + 1) ≫ read B (n + 1))

private theorem closed : data p f h 0 ≫ (raw p).d 0 1 = 0 := by
  apply coord_ext p (show (1 : ℤ) + -1 = 0 from rfl)
  · erw [Category.assoc, ← (proj p).comm, ← Category.assoc, data, pair_proj,
      Category.assoc, read_closed, comp_zero, zero_comp]
  · have e := h.comm 0
    rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex,
      zero_f, add_zero, comp_f] at e
    erw [Category.assoc, d_hcoord p 0 1 (-1) rfl rfl, comp_sub, data, pair_proj_assoc,
      pair_hcoord_assoc, Category.assoc, ← read_map, ← Category.assoc, e,
      Category.assoc, read_d, Category.assoc, sub_self, zero_comp]

private theorem data_comm (i : ℕ) : data p f h (i + 1) ≫
    (raw p).d (-((i + 1 : ℕ) : ℤ)) (-(i : ℤ)) = D.d (i + 1) i ≫ data p f h i := by
  apply coord_ext p (show -(i : ℤ) + -1 = -((i + 1 : ℕ) : ℤ) by omega)
  · rw [Category.assoc, ← (proj p).comm, ← Category.assoc, data, pair_proj,
      Category.assoc, ← tr_d, ← Category.assoc, f.comm,
      Category.assoc, Category.assoc (D.d _ _), data, pair_proj]
  · have e := h.comm (i + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
      zero_f, add_zero, comp_f] at e
    rw [Category.assoc, d_hcoord p (-((i + 1 : ℕ) : ℤ)) (-(i : ℤ))
        (-((i + 2 : ℕ) : ℤ)) (by omega) (by omega), comp_sub, data, pair_proj_assoc,
      pair_hcoord_assoc, Category.assoc, ← read_map, ← Category.assoc, e,
      add_comp, Category.assoc (h.hom (i + 1) _), tr_d,
      Category.assoc (h.hom (i + 1) _), add_sub_cancel_right,
      Category.assoc (D.d _ _), Category.assoc (D.d _ _), data, pair_hcoord]

private def component : ∀ i : ℕ, { a : D.X i ⟶ (fiber p).X i //
    a ≫ read (raw p) i = data p f h i }
  | 0 => by
    have hb : embeddingDownNat.BoundaryLE 0 :=
      embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
        (by intro i; change -(i : ℤ) ≠ 1; omega)
    refine ⟨(raw p).liftCycles (i := 0) (data p f h 0) 1
      ((up ℤ).next_eq' (by decide : (up ℤ).Rel 0 1)) (closed p f h) ≫
      ((raw p).truncLE'XIsoCycles embeddingDownNat (i' := 0) rfl hb).inv, ?_⟩
    rw [TruncatedHom.read, Category.assoc, Iso.inv_hom_id_assoc, liftCycles_i]
  | i + 1 => by
    refine ⟨data p f h (i + 1) ≫ (atSucc (raw p) i).inv, ?_⟩
    rw [TruncatedHom.read, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A chain map and a specified nullhomotopy give a map into the fiber. -/
def lift : D ⟶ fiber p where
  f i := (component p f h i).val
  comm' := by
    intro i j e
    change j + 1 = i at e
    subst i
    apply (cancel_mono (read (raw p) j)).mp
    rw [Category.assoc, tr_d, ← Category.assoc, (component p f h _).property,
      data_comm, Category.assoc, (component p f h _).property]

theorem lift_projection : lift p f h ≫ projection p = f := by
  ext1 i
  apply (cancel_mono (read A i)).mp
  rw [comp_f, Category.assoc, projection, read_map, ← Category.assoc]
  exact ((congrArg (· ≫ (proj p).f _) (component p f h i).property)).trans
    (pair_proj p _ _ _)

theorem lift_path (i : ℕ) :
    (lift p f h).f i ≫ path p i = h.hom i (i + 1) := by
  apply (cancel_mono (read B (i + 1))).mp
  rw [Category.assoc, path_read, ← Category.assoc]
  dsimp only [lift]
  rw [(component p f h i).property, data, pair_hcoord]

theorem ext {a b : D ⟶ fiber p} (ha : a ≫ projection p = b ≫ projection p)
    (hb : ∀ i, a.f i ≫ path p i = b.f i ≫ path p i) : a = b := by
  ext1 i
  apply (cancel_mono (read (raw p) i)).mp
  apply coord_ext p (show -(i : ℤ) + -1 = -((i + 1 : ℕ) : ℤ) by omega)
  · rw [Category.assoc, Category.assoc, ← read_map, ← Category.assoc,
      ← Category.assoc, ← comp_f, ← comp_f]
    exact congrArg (fun t => t.f i ≫ read A i) ha
  · rw [Category.assoc, Category.assoc, ← path_read, ← Category.assoc,
      ← Category.assoc, hb]

/-- The fiber represents chain maps equipped with a specified nullhomotopy
of their composite. The equations fix every possibly nonzero component. -/
theorem existsUnique_lift :
    ∃! l : D ⟶ fiber p, l ≫ projection p = f ∧
      ∀ i, l.f i ≫ path p i = h.hom i (i + 1) := by
  refine ⟨lift p f h, ⟨lift_projection p f h, lift_path p f h⟩, ?_⟩
  intro l hl
  exact ConnectiveFiber.ext p (hl.1.trans (lift_projection p f h).symm)
    (fun i => (hl.2 i).trans (lift_path p f h i).symm)

end Lifting
end GLCFoundations.ConnectiveFiber
