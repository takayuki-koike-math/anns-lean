module

public import Oka.AbPointCohomology

/-! Finite sums of abelian sheaves observed by stalks or cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AbPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport
variable {Z : Type} [TopologicalSpace Z] {F G L D : AbSheaf Z}
variable (x : Z) (a : F ⟶ G) (b : G ⟶ L)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {n : ℕ}

abbrev copies (F : AbSheaf Z) (n : ℕ) : AbSheaf Z := ⨁ fun _ : Fin n => F

abbrev put (F : AbSheaf Z) (i : Fin n) : F ⟶ copies F n :=
  biproduct.ι (fun _ : Fin n => F) i

abbrev get (F : AbSheaf Z) (i : Fin n) : copies F n ⟶ F :=
  biproduct.π (fun _ : Fin n => F) i

def row (v : Fin n → (F ⟶ G)) : copies F n ⟶ G :=
  biproduct.desc (f := fun _ : Fin n => F) v

def column (v : Fin n → (F ⟶ G)) : F ⟶ copies G n :=
  biproduct.lift (f := fun _ : Fin n => G) v

theorem row_put (v : Fin n → (F ⟶ G)) (i : Fin n) : put F i ≫ row v = v i :=
  biproduct.ι_desc _ _

theorem column_get (v : Fin n → (F ⟶ G)) (i : Fin n) : column v ≫ get G i = v i :=
  biproduct.lift_π _ _

variable (P : AbSheaf Z ⥤ AddCommGrpCat.{0}) [P.Additive]

theorem apply_zero (z : P.obj F) : apply P (0 : F ⟶ G) z = 0 := by
  unfold apply
  rw [CategoryTheory.Functor.map_zero]
  rfl

theorem apply_sum (v : Fin n → (F ⟶ G)) (z : P.obj F) :
    apply P (∑ i, v i) z = ∑ i, apply P (v i) z := by
  let h : (F ⟶ G) →+ P.obj G :=
    { toFun := fun t => apply P t z
      map_zero' := apply_zero P z
      map_add' := fun t w => by
        unfold apply
        rw [CategoryTheory.Functor.map_add]
        rfl }
  exact map_sum h v _

def pack (s : Fin n → P.obj F) : P.obj (copies F n) :=
  ∑ i, apply P (put F i) (s i)

theorem unpack (s : Fin n → P.obj F) (i : Fin n) :
    apply P (get F i) (pack P s) = s i := by
  rw [pack,map_sum,Finset.sum_eq_single i]
  · rw [← apply_comp,biproduct.ι_π_self,apply_id]
  · intro j _ h
    rw [← apply_comp,biproduct.ι_π_ne _ h,apply_zero]
  · simp

theorem total (s : P.obj (copies F n)) :
    pack P (fun i => apply P (get F i) s) = s := by
  simp only [pack,← apply_comp,← apply_sum]
  rw [show ∑ i : Fin n, get F i ≫ put F i = 𝟙 _ from biproduct.total,apply_id]

def unpackEquiv (F : AbSheaf Z) (n : ℕ) :
    P.obj (copies F n) ≃+ (Fin n → P.obj F) where
  toFun s i := apply P (get F i) s
  invFun := pack P
  left_inv := total P
  right_inv s := funext (unpack P s)
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem apply_row (v : Fin n → (F ⟶ G)) (s : P.obj (copies F n)) :
    apply P (row v) s = ∑ i, apply P (v i) (apply P (get F i) s) := by
  conv_lhs => rw [← total P s]
  simp only [pack,map_sum,← apply_comp,Category.assoc,row_put]
end Oka.Grauert.AbPoint
