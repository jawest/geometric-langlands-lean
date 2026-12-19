import GLCCappedCylinder
open CategoryTheory Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones Assembly
open PathExtension EndpointPath
variable {J : Type u} [SmallCategory J] {n : ℕ}

abbrev forgetTime (J : Type u) [SmallCategory J] : shape (J × ℕ) ⟶ shape J :=
  SSet.uliftFunctor.{u+1}.map (nerveMap (CategoryTheory.Prod.fst J ℕ))

abbrev atZero (J : Type u) [SmallCategory J] : shape J ⟶ shape (J × ℕ) :=
  SSet.uliftFunctor.{u+1}.map (nerveMap (CategoryTheory.Prod.sectL J (0 : ℕ)))

def delay (x : ComposableArrows (J × ℕ) n) (i : I.{u+1} _⦋n⦌) : ComposableArrows (J × ℕ) n where
  obj j := ((x.obj j).1,if i.down.toOrderHom j = 0 then 0 else (x.obj j).2)
  map {j l} f := ((x.map f).1,homOfLE (by
    have a := i.down.toOrderHom.monotone (leOfHom f)
    split
    · exact Nat.zero_le _
    next h =>
      rw [if_neg (fun t => h (le_antisymm (a.trans t.le) (Fin.zero_le _)))]
      exact leOfHom (x.map f).2))
  map_id j := by
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    exact (show (x.map (𝟙 j)).1 = 𝟙 (x.obj j).1 by rw [x.map_id]; rfl)
  map_comp f g := by
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    exact (show (x.map (f ≫ g)).1 = (x.map f ≫ x.map g).1 by rw [x.map_comp])

def slide (J : Type u) [SmallCategory J] : shape (J × ℕ) ⊗ I ⟶ shape (J × ℕ) where
  app t z := ULift.up (delay (n := t.unop.len) z.1.down z.2)
  naturality _ _ _ := rfl

theorem start (J : Type u) [SmallCategory J] :
    endpoint _ 0 ≫ slide J = forgetTime J ≫ atZero J := rfl

theorem finish (J : Type u) [SmallCategory J] :
    endpoint _ 1 ≫ slide J = 𝟙 _ := rfl

theorem noTop (J : Type u) [SmallCategory J] : NoWeakTop (J × ℕ) :=
  fun a => ⟨(a.1,a.2+1),⟨fun f => Nat.not_succ_le_self _ (leOfHom f.2)⟩⟩

theorem countable [Countable (Ar J)] : Countable (Ar (J × ℕ)) := by
  haveI : Countable J := Function.Injective.countable (f := (fun j : J => label (𝟙 j)))
    (fun _ _ t => congrArg Sigma.fst t)
  haveI (j k : J) : Countable (j ⟶ k) :=
    Function.Injective.countable (f := (fun f : j ⟶ k => label f))
      (fun a b e => by cases e; rfl)
  haveI (x y : J × ℕ) : Countable (x ⟶ y) :=
    inferInstanceAs (Countable ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)))
  unfold Ar
  infer_instance

theorem restrict_initial {S : SSet.{u+1}} [SSet.Quasicategory S] (d : shape J ⟶ S)
    {x : ConeData (forgetTime J ≫ d) 0} (h : IsColimitVertex (forgetTime J ≫ d) x) :
    IsColimitVertex d ((restrict (atZero J) (d := forgetTime J ≫ d) (e := d) rfl).app _ x) :=
  descend (forgetTime J) (atZero J) rfl (slide J) rfl (start J) (finish J) h

end GLCFoundations.FilteredField.Capped
