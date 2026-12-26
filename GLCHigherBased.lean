import GLCHigherPrism

/-! Based right spheres modulo elementary relative homotopies. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open MonoidalCategory Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.HigherRight
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}


variable {n : ℕ}

abbrev E (A X : Ch k) (n : ℕ) := HigherMoore.closed (M A X) n

def encode (x : E A X n) : S A X n :=
  ⟨put _ x.val, fun i => (put_face _ i).trans (congrArg (put n) (x.property i))⟩

def decode (x : S A X n) : E A X n :=
  ⟨get _ x.val, fun i => by rw [get_face,x.property,zeroAt,get_put]⟩

theorem decode_encode (x : E A X n) : decode (encode x) = x :=
  Subtype.ext (get_put _ x.val)

theorem encode_decode (x : S A X n) : Based x (encode (decode x)) := by
  obtain ⟨y,h,e⟩ := reduction x
  exact (show y = encode (decode x) from Subtype.ext e) ▸ h

def cls (x : S A X n) : mappingHomology k (n+1) A X :=
  HigherMoore.cls (M A X) n (decode x)

theorem step_eq {x y : S A X n} (s : Step x y) : cls x = cls y := by
  obtain ⟨i,t,a,b,c⟩ := s
  apply HigherMoore.adjacent _ (decode x) (decode y) i (get _ t)
  · rw [get_face,a]; rfl
  · rw [get_face,b]; rfl
  intro j r u
  rw [get_face,c _ r u,zeroAt,get_put]

theorem lift_step (x y : E A X n)
    (h : HigherMoore.cls _ n x = HigherMoore.cls _ n y) :
    Step (encode x) (encode y) := by
  obtain ⟨t,a,b,c⟩ := HigherMoore.realize _ x y h
  refine ⟨0,put _ t,?_,?_,?_⟩
  · rw [put_face,Fin.castSucc_zero,a]; rfl
  · rw [put_face,show (0 : Fin (n+2)).succ = 1 from rfl,b]; rfl
  intro j r u
  rw [put_face,c _ r u]

theorem based_iff (x y : S A X n) : Based x y ↔ cls x = cls y := by
  constructor
  · intro h
    induction h with
    | rel _ _ e => exact step_eq e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  intro h
  exact .trans _ _ _ (encode_decode x)
    (.trans _ _ _ (.rel _ _ (lift_step (decode x) (decode y) h))
      (.symm _ _ (encode_decode y)))

theorem onto : Function.Surjective (cls (A:=A) (X:=X) (n:=n)) := by
  intro c
  obtain ⟨x,e⟩ := HigherMoore.onto (M A X) n c
  exact ⟨encode x,by rw [cls,decode_encode,e]⟩

def unit (A X : Ch k) (n : ℕ) : S A X n := encode 0
theorem unit_cls : cls (unit A X n) = 0 := by rw [cls,unit,decode_encode,map_zero]

def rel (A X : Ch k) (n : ℕ) : Setoid (S A X n) where
  r := Based
  iseqv := ⟨fun x => .refl x,fun h => .symm _ _ h,fun h g => .trans _ _ _ h g⟩

abbrev Classes (A X : Ch k) (n : ℕ) := Quotient (rel A X n)
abbrev name (x : S A X n) : Classes A X n := Quotient.mk (rel A X n) x

theorem name_eq (x y : S A X n) : name x = name y ↔ Based x y :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

def classify (A X : Ch k) (n : ℕ) : Classes A X n ≃ mappingHomology k (n+1) A X := by
  let f : Classes A X n → mappingHomology k (n+1) A X :=
    Quotient.lift cls (fun x y h => (based_iff x y).mp h)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    exact fun h => Quotient.sound ((based_iff x y).mpr h)
  intro t
  obtain ⟨x,e⟩ := onto t
  exact ⟨name x,e⟩

theorem classify_name (x : S A X n) : classify A X n (name x) = cls x := rfl

end GLCFoundations.FilteredField.HigherRight
