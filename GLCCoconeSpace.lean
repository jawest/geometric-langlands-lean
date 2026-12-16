import GLCCoconeOrdinal

/-! # The simplicial set of cocones on an arbitrary diagram

A map from the join K ⋆ Δ[n] consists of a pure K part, a pure Δ[n]
part and mixed simplices. For x in K[p] we specify the mixed simplex on
[p] ⋆ [n]. Its restrictions along [q] → [p] and [m] → [n] give all
mixed simplices, with the pure faces imposed by two equalities of maps.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}


def mixed (S : SSet.{u}) (n : ℕ) : SSet.{u} where
  obj t := S.obj (op (block t.unop.len n))
  map θ := S.map (both (arr θ.unop) (𝟙 ⦋n⦌)).op
  map_id t := by
    change S.map (both (𝟙 ⦋t.unop.len⦌) (𝟙 ⦋n⦌)).op = _
    rw [both_id,op_id,CategoryTheory.Functor.map_id]
  map_comp {i j k} θ ψ := by
    change S.map (both (arr ψ.unop ≫ arr θ.unop) (𝟙 ⦋n⦌)).op = _
    rw [← Functor.map_comp,← op_comp,both_comp,Category.id_comp]

def diagram (S : SSet.{u}) (n : ℕ) : mixed S n ⟶ S where
  app t := S.map (front t.unop.len n).op
  naturality i j θ := by
    change S.map (both (arr θ.unop) (𝟙 ⦋n⦌)).op ≫ _ = _ ≫ S.map (arr θ.unop).op
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,front_both]

abbrev const (V : Type u) : SSet.{u} := (CategoryTheory.Functor.const _).obj V

def fixed (K : SSet.{u}) {V : Type u} (a : V) : K ⟶ const V where
  app _ _ := a
  naturality _ _ _ := rfl

def apex (S : SSet.{u}) (n : ℕ) : mixed S n ⟶ const (S _⦋n⦌) where
  app t := S.map (back t.unop.len n).op
  naturality i j θ := by
    change S.map (both (arr θ.unop) (𝟙 ⦋n⦌)).op ≫ S.map (back _ n).op =
      S.map (back _ n).op ≫ 𝟙 _
    rw [← Functor.map_comp,← op_comp,back_both,Category.id_comp,Category.comp_id]

def reindex (S : SSet.{u}) (f : ⦋m⦌ ⟶ ⦋n⦌) : mixed S n ⟶ mixed S m where
  app t := S.map (both (𝟙 ⦋t.unop.len⦌) f).op
  naturality i j θ := by
    change S.map (both (arr θ.unop) (𝟙 ⦋n⦌)).op ≫ _ = _ ≫ S.map (both (arr θ.unop) (𝟙 ⦋m⦌)).op
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,both_comp,both_comp,
      Category.id_comp,Category.comp_id,Category.comp_id,Category.id_comp]

theorem reindex_id (S : SSet.{u}) (n : ℕ) : reindex S (𝟙 ⦋n⦌) = 𝟙 _ := by
  apply NatTrans.ext
  funext t
  change S.map (both (𝟙 ⦋t.unop.len⦌) (𝟙 ⦋n⦌)).op = 𝟙 _
  rw [both_id,op_id,CategoryTheory.Functor.map_id]

theorem reindex_comp (S : SSet.{u}) (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    reindex S (f ≫ g) = reindex S g ≫ reindex S f := by
  apply NatTrans.ext
  funext t
  change S.map (both (𝟙 ⦋t.unop.len⦌) (f ≫ g)).op =
    S.map (both (𝟙 ⦋t.unop.len⦌) g).op ≫ S.map (both (𝟙 ⦋t.unop.len⦌) f).op
  rw [← Functor.map_comp,← op_comp,both_comp,Category.id_comp]

@[ext] structure ConeData (d : K ⟶ S) (n : ℕ) where
  tip : S _⦋n⦌
  cells : K ⟶ mixed S n
  base : cells ≫ diagram S n = d
  tail : cells ≫ apex S n = fixed K tip

variable {d : K ⟶ S}

def ConeData.pull (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ConeData d n) : ConeData d m where
  tip := S.map f.op x.tip
  cells := x.cells ≫ reindex S f
  base := by
    have e : reindex S f ≫ diagram S m = diagram S n := by
      apply NatTrans.ext
      funext t
      change S.map (both (𝟙 ⦋t.unop.len⦌) f).op ≫ S.map (front _ m).op = S.map (front _ n).op
      rw [← Functor.map_comp,← op_comp,front_both,Category.id_comp]
    rw [Category.assoc,e,x.base]
  tail := by
    apply NatTrans.ext
    funext t a
    change S.map (back _ m).op (S.map (both (𝟙 ⦋t.unop.len⦌) f).op (x.cells.app t a)) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,back_both,op_comp,FunctorToTypes.map_comp_apply]
    exact congrArg (S.map f.op) (congrFun (NatTrans.congr_app x.tail t) a)

def under (d : K ⟶ S) : SSet.{u} where
  obj t := ConeData d t.unop.len
  map θ := ConeData.pull (arr θ.unop)
  map_id t := by
    funext x
    change ConeData.pull (𝟙 ⦋t.unop.len⦌) x = x
    apply ConeData.ext <;> simp only [ConeData.pull,reindex_id,Category.comp_id,op_id,
      FunctorToTypes.map_id_apply]
  map_comp θ ψ := by
    funext x
    change ConeData.pull (arr ψ.unop ≫ arr θ.unop) x =
      ConeData.pull (arr ψ.unop) (ConeData.pull (arr θ.unop) x)
    apply ConeData.ext <;> simp only [ConeData.pull,reindex_comp,Category.assoc,op_comp,
      FunctorToTypes.map_comp_apply]

def target (d : K ⟶ S) : under d ⟶ S where
  app _ x := x.tip
  naturality _ _ _ := rfl

def restrict (a : L ⟶ K) {e : L ⟶ S} (h : a ≫ d = e) : under d ⟶ under e where
  app _ x := ⟨x.tip,a ≫ x.cells,by rw [Category.assoc,x.base,h],by rw [Category.assoc,x.tail]; rfl⟩
  naturality _ _ _ := rfl

theorem restrict_target (a : L ⟶ K) {e : L ⟶ S} (h : a ≫ d = e) :
    restrict a h ≫ target e = target d := rfl

end GLCFoundations.CoherentNerve.Cocones
