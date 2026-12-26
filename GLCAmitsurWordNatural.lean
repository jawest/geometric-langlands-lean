import GLCAmitsurWordEquiv

/-! Naturality for arbitrary input and output cochain maps. The maps on
words precompose and postcompose at the actual tensor stages. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWord
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Complex A}

open GLCAmitsurCanonicalFunctor GLCAmitsurCanonicalCosimplicial

variable {U V : Complex A} (f : U ⟶ X) (g : Y ⟶ V)

def both : Entries X Y →ₗ[A] Entries U V := (pre f).comp (post g)

theorem both_vert (o : Bool) (x : Entries X Y) :
    vertical o (both f g x) = both f g (vertical o x) := by
  simp only [both, LinearMap.comp_apply, vert_pre, vert_post]

theorem both_support {x : Entries X Y} {d : ℤ} (h : Supported d x) :
    Supported d (both f g x) := by
  intro m n e
  simp [both, pre, post, h m n e]

abbrev tensorMap (B : Type u) [CommRing B] [Algebra A B] (f : U ⟶ X) (i : SimplexCategory) :
    stage B U i ⟶ stage B X i := (cosimplicialMap (B := B) f).app i

theorem tensor_unit (B : Type u) [CommRing B] [Algebra A B] (i : SimplexCategory) :
    unitAt B U i ≫ tensorMap B f i = f ≫ unitAt B X i := by
  ext m y
  rfl

theorem tensor_leave (ε : B →ₗ[A] A) :
    tensorMap B g ⦋0⦌ ≫ leaveLin ε V = leaveLin ε Y ≫ g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b y
  change evalLin ε b • g.f n y = g.f n (evalLin ε b • y)
  rw [map_smul]

def moveRow (x : Row B X Y i) : Row B U V i :=
  fun j w => both f (tensorMap B g j) (x j w)

def moveRows (x : Rows B X Y) : Rows B U V := fun i => moveRow f g (x i)

def actL (B : Type u) [CommRing B] [Algebra A B] : Maps B X Y →ₗ[A] Maps B U V where
  toFun x i j w := both (tensorMap B f i) (tensorMap B g j) (x i j w)
  map_add' x y := by
    funext i j w
    exact map_add (both (tensorMap B f i) (tensorMap B g j)) (x i j w) (y i j w)
  map_smul' c x := by
    funext i j w
    exact map_smul (both (tensorMap B f i) (tensorMap B g j)) c (x i j w)

theorem act_legal {x : Maps B X Y} (h : Legal x) : Legal (actL f g B x) := by
  intro i j w
  rw [along_iff]
  intro b m n
  let r := changeOf A B (comp w) b
  have a : (tensorActions B U |>.act i b).f m ≫ (tensorMap B f i).f m =
      (tensorMap B f i).f m ≫ ((tensorActions B X).act i b).f m :=
    congrArg (fun z => z.f m) ((canonicalMap (B := B) f).action_comm i.len b)
  have c : ((tensorActions B Y).act j r).f n ≫ (tensorMap B g j).f n =
      (tensorMap B g j).f n ≫ ((tensorActions B V).act j r).f n :=
    congrArg (fun z => z.f n) ((canonicalMap (B := B) g).action_comm j.len r)
  have e := (along_iff _ _ _ _).mp (h i j w) b m n
  change _ ≫ (tensorMap B f i).f m ≫ x i j w m n ≫ (tensorMap B g j).f n =
    ((tensorMap B f i).f m ≫ x i j w m n ≫ (tensorMap B g j).f n) ≫ _
  rw [← Category.assoc, a, Category.assoc, ← Category.assoc _ (x i j w m n), e,
    Category.assoc, c, Category.assoc, Category.assoc]

theorem act_ok {d : ℤ} {x : Maps B X Y} (h : Admissible d x) :
    Admissible d (actL f g B x) := by
  refine ⟨act_legal f g h.1, ?_, fun i j w => both_support _ _ (h.2.2 i j w)⟩
  intro i j w z
  change both _ _ (x i j w) = _
  rw [h.2.1 i j w z, map_zero]

theorem read_act (x : Maps B X Y) : readRows (actL f g B x) = moveRows f g (readRows x) := by
  funext i j w m n
  simp only [readRows, actL, LinearMap.coe_mk, AddHom.coe_mk, moveRows, moveRow, both,
    LinearMap.comp_apply, post, pre, ← Category.assoc, ← HomologicalComplex.comp_f, tensor_unit]

theorem act_extend (x : Rows B X Y) :
    actL f g B (extendRows x) = extendRows (moveRows f g x) := by
  have e := extend_read (act_legal f g (legal x))
  rw [read_act, read_extend] at e
  exact e.symm

theorem move_rest (x : Row B X Y i) : rest (moveRow f g x) = moveRow f g (rest x) := by
  funext j w
  induction w with
  | nil => simp [rest, moveRow]
  | cons a w ih =>
    have p : prefixRow a (moveRow f g x) = moveRow f g (prefixRow a x) := rfl
    have h : merge a (moveRow f g x) = moveRow f g (merge a x) := by
      funext k v
      cases v with
      | cons => rfl
      | nil =>
        funext m n
        have t := congrArg (fun z => z.f n) ((cosimplicialMap (B := B) g).naturality a)
        simp only [HomologicalComplex.comp_f] at t
        simp only [merge, moveRow, both, LinearMap.comp_apply, post, pre, LinearMap.coe_mk,
          AddHom.coe_mk, Category.assoc, tensorMap, diagramOf, cosimplicialFunctor, t]
    rw [rest, h, p, ih]
    simp only [moveRow, rest, map_sub]

theorem move_total (o : Bool) (x : Rows B X Y) :
    total o (moveRows f g x) = moveRows f g (total o x) := by
  funext i j w
  have h : front (moveRows f g x) i j w = both f (tensorMap B g j) (front x i j w) := by
    cases w with
    | nil => simp [front]
    | cons => rfl
  simp only [total, hor, signed, Pi.add_apply, Pi.sub_apply, h, moveRows, move_rest]
  simp only [moveRow, map_add, map_sub, signed, Pi.add_apply, Pi.sub_apply]
  unfold axis
  split <;> simp [both_vert]

theorem act_D (o : Bool) (x : Maps B X Y) :
    mapD o (actL f g B x) = actL f g B (mapD o x) := by
  rw [mapD, mapD, read_act, move_total, act_extend]

theorem strict_d (X Y : Complex A) (d : ℤ) :
    (strictHom X Y).d d (d+1) = ModuleCat.ofHom (strictStep X Y d) :=
  CochainComplex.of_d _ _ _ _

theorem product_d (B : Type u) [CommRing B] [Algebra A B] (X Y : Complex A) (d : ℤ) :
    (productHom B X Y).d d (d+1) = ModuleCat.ofHom (productStep B X Y d) :=
  CochainComplex.of_d _ _ _ _

def strictChange : strictHom X Y ⟶ strictHom U V where
  f d := ModuleCat.ofHom (show strictPart X Y d →ₗ[A] strictPart U V d from
    (both f g).restrict (fun _ h => both_support f g h))
  comm' := by
    intro d e h
    change d+1 = e at h; subst e
    rw [strict_d, strict_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact both_vert f g (oddD d) x.val

def productChange (B : Type u) [CommRing B] [Algebra A B] :
    productHom B X Y ⟶ productHom B U V where
  f d := ModuleCat.ofHom (show productPart B X Y d →ₗ[A] productPart B U V d from
    (actL f g B).restrict (fun _ h => act_ok f g h))
  comm' := by
    intro d e h
    change d+1 = e at h; subst e
    rw [product_d, product_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact act_D f g (oddD d) x.val

theorem inclusion_natural (B : Type u) [CommRing B] [Algebra A B] :
    inclusion X Y B ≫ productChange f g B = strictChange f g ≫ inclusion U V B := by
  apply HomologicalComplex.hom_ext
  intro d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change actL f g B (extendRows (atVertices B x.val)) = extendRows (atVertices B (both f g x.val))
  rw [act_extend]
  apply congrArg extendRows
  funext i j w
  cases w with
  | cons => simp [moveRows, moveRow, atVertices]
  | nil =>
    funext m n
    have e := congrArg (fun z => z.f n) (tensor_unit g B i)
    simp only [HomologicalComplex.comp_f] at e
    simp only [moveRows, moveRow, atVertices, both, LinearMap.comp_apply, pre, post,
      LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, e]

theorem projection_natural (ε : B →ₗ[A] A) :
    productChange f g B ≫ projection U V ε = projection X Y ε ≫ strictChange f g := by
  apply HomologicalComplex.hom_ext
  intro d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change baseL ε (readRows (actL f g B x.val)) = both f g (baseL ε (readRows x.val))
  rw [read_act]
  funext m n
  have e := congrArg (fun z => z.f n) (tensor_leave g ε)
  simp only [HomologicalComplex.comp_f] at e
  simp only [baseL, moveRows, moveRow, both, LinearMap.comp_apply, pre, post,
    LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, e]

theorem discard_natural (ε : B →ₗ[A] A) (i : SimplexCategory) :
    tensorMap B g (T i) ≫ GLCAmitsurBarLinear.discard ε V i =
      GLCAmitsurBarLinear.discard ε Y i ≫ tensorMap B g i := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b y
  rfl

theorem move_insert (ε : B →ₗ[A] A) (a : l ⟶ T i) (x : Row B X Y l) :
    insertAt ε a (moveRow f g x) = moveRow f g (insertAt ε a x) := by
  funext j w m n
  have e := congrArg (fun z => z.f n) (discard_natural g ε j)
  simp only [HomologicalComplex.comp_f] at e
  simp only [insertAt, stretch, prefixRow, moveRow, both, LinearMap.comp_apply, pre, post,
    LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, e]

theorem move_prism (ε : B →ₗ[A] A) (x : Row B X Y i) :
    prism ε (moveRow f g x) = moveRow f g (prism ε x) := by
  funext j w
  induction w with
  | nil => rw [prism, move_insert]; rfl
  | cons a w ih =>
    have p : prefixRow a (moveRow f g x) = moveRow f g (prefixRow a x) := rfl
    rw [prism, p, ih, move_insert]
    simp only [moveRow, prism, map_sub]

theorem act_K (ε : B →ₗ[A] A) (x : Maps B X Y) :
    mapK ε (actL f g B x) = actL f g B (mapK ε x) := by
  rw [mapK, mapK, read_act, act_extend]
  apply congrArg extendRows
  funext i j w
  simp only [K, moveRows, move_insert, move_prism, Pi.sub_apply]
  simp only [moveRow, Pi.sub_apply, map_sub]

theorem back_natural (ε : B →ₗ[A] A) (d e : ℤ) (h : (ComplexShape.up ℤ).Rel e d) :
    (productChange f g B).f d ≫ stepBack U V ε d e h =
      stepBack X Y ε d e h ≫ (productChange f g B).f e := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact act_K f g ε x.val

/-- A bounded source gives a real column cutoff in every total degree.
There is no boundedness requirement on the target. -/
theorem cutoff {N : ℕ} (h : ∀ m, N < m → Limits.IsZero (X.X m))
    {d : ℤ} (x : productPart B X Y d) (w : Word i j) (hw : (N : ℤ)+d < len w) :
    x.val i j w = 0 := by
  have a : Admissible d x.val := x.property
  have z : readRows x.val i j w = 0 := by
    funext m n
    by_cases u : N < m
    · exact (h m u).eq_of_src _ _
    · exact (read_ok a).2 i j w m n (by omega)
  rw [← extend_read a.1]
  funext m n
  simp only [extendRows, z, Pi.zero_apply, prolong_zero]

open GLCAmitsurBarCycles

/-- At degree zero inclusion is the actual cosimplicial family of the
input chain map with the strict tracks of the original three columns. -/
theorem from_strict (B : Type u) [CommRing B] [Algebra A B] :
    low (extendRows (atVertices B (diagonal f))) = coordinates (fromBase B f) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    apply along_ext (𝟙 i) (legal _ i i (nil i)) ((fromBase_mem B f).1 i)
    intro m n
    rw [extendRows, prolong_gen]
    change diagonal f m n ≫ gen B X i n =
      gen B U i m ≫ diagonal (tensorMap B f i) m n
    by_cases h : m = n
    · subst n
      rw [diagonal_apply, diagonal_apply]
      exact (congrArg (fun z => z.f m) (tensor_unit f B i)).symm
    · simp [diagonal, h]
  · funext i j a m n
    exact prolong_zero (comp (cons a (nil j)))
  · funext i j k a b m n
    change -(prolong U X (comp (cons a (cons b (nil k)))) m n (0 : U.X m ⟶ (stage B X k).X n)) = 0
    rw [prolong_zero, neg_zero]

/-- Closed degree-zero entries of the smaller complex are precisely
ordinary chain maps, without any choice of representative. -/
theorem strict_closed_iff (x : strictPart X Y 0) :
    strictStep X Y 0 x = 0 ↔ ∃! a : X ⟶ Y, diagonal a = x.val := by
  have t : Supported 0 x.val := x.property
  constructor
  · intro h
    have z : vertical false x.val = 0 := congrArg Subtype.val h
    let a : X ⟶ Y := {
      f := fun m => x.val m m
      comm' := by
        intro m n e
        change m+1 = n at e; subst n
        apply sub_eq_zero.mp
        rw [sub_eq_add_neg]
        exact congrFun (congrFun z m) (m+1) }
    refine ⟨a, ?_, ?_⟩
    · funext m n
      by_cases e : m = n
      · subst n; exact diagonal_apply a m
      · rw [diagonal, dif_neg e, t _ _ (by omega)]
    · intro b hb
      apply HomologicalComplex.hom_ext
      intro m
      rw [← diagonal_apply b m, hb]
  · rintro ⟨a,h,_⟩
    apply Subtype.ext
    change vertical false x.val = 0
    funext m n
    by_cases e : m+1 = n
    · subst n
      change x.val m m ≫ Y.d m (m+1) + -(X.d m (m+1) ≫ x.val (m+1) (m+1)) = 0
      rw [← h, diagonal_apply, diagonal_apply, a.comm, add_neg_cancel]
    · exact vert_support false t m n (by omega)

end
end GLCAmitsurWord
