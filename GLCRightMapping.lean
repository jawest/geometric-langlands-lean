import GLCNerveAssembly

/-!
# Right mapping spaces of the coherent nerve

The fiber of the right slice at X has (n+1)-simplices with initial
n-face constant at X and last vertex Y. Restrictions adjoin a new
largest element to the ordinal map.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.CoherentNerve.Right
open Corner

variable {n m l : ℕ}

def initial (n : ℕ) : ⦋n⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.castSucc, fun _ _ h => h⟩

def tip (n : ℕ) := SimplexCategory.const ⦋0⦌ ⦋n+1⦌ (Fin.last (n+1))

private def addTop (θ : ⦋m⦌ ⟶ ⦋n⦌) : Fin (m+2) → Fin (n+2) :=
  Fin.lastCases (Fin.last _) (fun i => (θ.toOrderHom i).castSucc)

def extend (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m+1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨addTop θ, by
    intro a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [addTop, Fin.castSucc_lt_last, Fin.last_le_iff]
    · exact fun _ => Fin.le_last _
    exact fun h => θ.toOrderHom.monotone h⟩

@[simp] theorem extend_old (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m+1)) :
    (extend θ).toOrderHom i.castSucc = (θ.toOrderHom i).castSucc := by
  simp [extend, addTop]

@[simp] theorem extend_tip (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (extend θ).toOrderHom (Fin.last _) = Fin.last _ := by
  simp [extend, addTop]

theorem extend_id (n : ℕ) : extend (𝟙 ⦋n⦌) = 𝟙 _ := by
  ext i : 3
  induction i using Fin.lastCases <;> simp [extend, addTop]

theorem extend_comp (θ : ⦋l⦌ ⟶ ⦋m⦌) (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    extend (θ ≫ ψ) = extend θ ≫ extend ψ := by
  ext i : 3
  induction i using Fin.lastCases <;> simp [extend, addTop]

abbrev arr {i j : SimplexCategory} (θ : i ⟶ j) : ⦋i.len⦌ ⟶ ⦋j.len⦌ := θ

variable {S : SSet.{u}} (X Y : S _⦋0⦌)

/-- The standard right mapping-space model, with both restrictions imposed
as equalities of simplices of the given simplicial set. -/
def space : SSet.{u} where
  obj j := {a : S _⦋j.unop.len+1⦌ //
    S.map (initial _).op a = S.map (SimplexCategory.const _ ⦋0⦌ 0).op X ∧
    S.map (tip _).op a = Y}
  map {i j} θ a := ⟨S.map (extend (arr θ.unop)).op a.val, by
    have h : initial j.unop.len ≫ extend (arr θ.unop) = (arr θ.unop) ≫ initial i.unop.len := by
      ext z : 3
      exact extend_old (arr θ.unop) z
    have e : tip j.unop.len ≫ extend (arr θ.unop) = tip i.unop.len := by
      ext z : 3
      exact extend_tip (arr θ.unop)
    constructor
    · rw [← FunctorToTypes.map_comp_apply, ← op_comp, h, op_comp,
        FunctorToTypes.map_comp_apply, a.property.1, ← FunctorToTypes.map_comp_apply, ← op_comp]
      rfl
    · rw [← FunctorToTypes.map_comp_apply, ← op_comp, e, a.property.2]⟩
  map_id j := by
    funext a
    apply Subtype.ext
    change S.map (extend (𝟙 ⦋j.unop.len⦌)).op a.val = a.val
    rw [extend_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {i j k} θ ψ := by
    funext a
    apply Subtype.ext
    change S.map (extend ((arr ψ.unop) ≫ (arr θ.unop))).op a.val =
      S.map (extend (arr ψ.unop)).op (S.map (extend (arr θ.unop)).op a.val)
    rw [extend_comp, op_comp, FunctorToTypes.map_comp_apply]

abbrev old (i : V.{u} n) : V.{u} (n+1) := ULift.up i.down.castSucc
abbrev endPt (n : ℕ) := last.{u} (n+1)

theorem casesPt (x : V.{u} (n+1)) : (∃ i, x = old i) ∨ x = endPt n := by
  obtain ⟨x⟩ := x
  induction x using Fin.lastCases with
  | last => exact Or.inr rfl
  | cast i => exact Or.inl ⟨ULift.up i, rfl⟩

theorem old_ne (i : V.{u} n) : old i ≠ endPt n :=
  fun e => (Fin.castSucc_lt_last i.down).ne (congrArg ULift.down e)

theorem le_end (i : V.{u} (n+1)) : i ≤ endPt n := Fin.le_last i.down

abbrev leg (i : V.{u} n) := paths (old i) (endPt n)

section
variable {J L : Type u} [LinearOrder J] [LinearOrder L] {i j k : J}
  {i' j' k' : L} {t : SimplexCategoryᵒᵖ}

abbrev join (x : (paths i j).obj t) (y : (paths j k).obj t) : (paths i k).obj t :=
  (sHomComp (pt i) (pt j) (pt k)).app t (x,y)

theorem flags_ext {a b : (paths i j).obj t} (h : ∀ l, (a.obj l).I = (b.obj l).I) : a = b :=
  CategoryTheory.Functor.ext (fun l => SimplicialThickening.Path.ext (h l))
    (fun _ _ _ => Subsingleton.elim _ _)

def push (f : J →o L) (hi : f i = i') (hj : f j = j') : paths i j ⟶ paths i' j' := by
  subst i' j'
  exact (SimplicialThickening.functor f).map (pt i) (pt j)

theorem push_set (f : J →o L) (hi : f i = i') (hj : f j = j')
    (a : (paths i j).obj t) (l : Fin (t.unop.len+1)) :
    (((push f hi hj).app t a).obj l).I = f '' (a.obj l).I := by
  subst i' j'
  rfl

theorem push_join (f : J →o L) (hi : f i = i') (hj : f j = j') (hk : f k = k')
    (a : (paths i j).obj t) (b : (paths j k).obj t) :
    (push f hi hk).app t (join a b) =
      join ((push f hi hj).app t a) ((push f hj hk).app t b) := by
  subst i' j' k'
  exact congrFun (NatTrans.congr_app ((SimplicialThickening.functor f).map_comp
    (pt i) (pt j) (pt k)) t) (a,b)

end

/-- An n-simplex in the flag model is a compatible family of maps from the
actual path cubes into K. Prefixing paths in the constant face acts trivially. -/
@[ext] structure Family (K : SSet.{u}) (n : ℕ) where
  maps : ∀ i : V.{u} n, leg i ⟶ K
  prepend : ∀ (i j : V.{u} n) (t : SimplexCategoryᵒᵖ)
    (a : (paths (old i) (old j)).obj t) (b : (leg j).obj t),
    (maps i).app t (join a b) = (maps j).app t b

abbrev act (θ : ⦋m⦌ ⟶ ⦋n⦌) : V.{u} m →o V.{u} n := θ.toOrderHom.uliftMap
theorem act_old (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) :
    act (extend θ) (old i) = old (act θ i) := ULift.ext _ _ (extend_old θ i.down)
theorem act_end (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    act (extend θ) (endPt.{u} m) = endPt n := ULift.ext _ _ (extend_tip θ)

variable {K L : SSet.{u}}

def Family.reindex (θ : ⦋m⦌ ⟶ ⦋n⦌) (z : Family K n) : Family K m where
  maps i := push (act (extend θ)) (act_old θ i) (act_end θ) ≫ z.maps (act θ i)
  prepend i j t a b := by
    change (z.maps (act θ i)).app t ((push (act (extend θ)) (act_old θ i) (act_end θ)).app t (join a b)) = _
    rw [push_join _ _ (act_old θ j), z.prepend]
    rfl

def flags (K : SSet.{u}) : SSet.{u} where
  obj t := Family K t.unop.len
  map θ := Family.reindex (arr θ.unop)
  map_id t := by
    funext z
    apply Family.ext
    funext i
    apply NatTrans.ext
    funext l a
    apply congrArg ((z.maps i).app l)
    apply flags_ext
    intro r
    rw [push_set]
    change act (extend (𝟙 ⦋t.unop.len⦌)) '' _ = _
    rw [extend_id]
    exact Set.image_id _
  map_comp {i j k} θ ψ := by
    funext z
    apply Family.ext
    funext x
    apply NatTrans.ext
    funext t a
    apply congrArg ((z.maps (act (arr (ψ.unop ≫ θ.unop)) x)).app t)
    apply flags_ext
    intro r
    rw [push_set, push_set, push_set, Set.image_image]
    change act (extend (arr ψ.unop ≫ arr θ.unop)) '' _ = _
    rw [extend_comp]
    rfl

def flagsMap (f : K ⟶ L) : flags K ⟶ flags L where
  app _ z := {
    maps := fun i => z.maps i ≫ f
    prepend := fun i j t a b => congrArg (f.app t) (z.prepend i j t a b) }
  naturality _ _ _ := rfl

end GLCFoundations.CoherentNerve.Right
