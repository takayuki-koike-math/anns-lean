module

public import Oka.FlatRowExact

/-! Relations among global sections of the base act on all finite powers of the coefficient sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}

def scalarMap (M : SheafOfModules.{0} R) : Coeff S ⊤ →+ (M ⟶ M) where
  toFun z := times T M (pull u.σ ⊤ z)
  map_zero' := by rw [map_zero,times_zero]
  map_add' z w := by rw [map_add,times_add]

def columnMap (M : SheafOfModules.{0} R) (a : Fin m → Fin n → Coeff S ⊤) :
    copies M m ⟶ copies M n :=
  matrixMap (fun j i => scalarMap u M (a j i))

def rowMap (M : SheafOfModules.{0} R) (b : Fin n → Coeff S ⊤) :
    copies M n ⟶ M :=
  sumMap (fun i => scalarMap u M (b i))

theorem column_row (M : SheafOfModules.{0} R)
    {a : Fin m → Fin n → Coeff S ⊤} {b : Fin n → Coeff S ⊤}
    (h : ∀ j, ∑ i, b i * a j i = 0) :
    columnMap u M a ≫ rowMap u M b = 0 := by
  apply matrixMap_zero
  intro j
  rw [← map_zero (scalarMap u M),← h j,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.comm]
  exact (times_mul T M (pull u.σ ⊤ (a j i)) (pull u.σ ⊤ (b i))).symm.trans
    (congrArg (times T M) (map_mul (pull u.σ ⊤) (a j i) (b i)).symm)

theorem Values.exact_of_solve (V : Values R) {a : M ⟶ N} {b : N ⟶ L} (h : a ≫ b = 0)
    (t : ∀ x, V.map b x = 0 → ∃ y, V.map a y = x) :
    Function.Exact (V.map a) (V.map b) := by
  intro x
  refine ⟨t x,?_⟩
  rintro ⟨y,rfl⟩
  rw [← V.comp,h,V.zero]

theorem Values.relations (V : Values R) (a : Fin m → Fin n → Coeff S ⊤)
    (b : Fin n → Coeff S ⊤) :
    Function.Exact (V.map (columnMap u M a)) (V.map (rowMap u M b)) ↔
    ∀ x : Fin n → V.space M, (∑ i, V.map (scalarMap u M (b i)) (x i) = 0) ↔
      ∃ y : Fin m → V.space M, ∀ i, x i = ∑ j, V.map (scalarMap u M (a j i)) (y j) :=
  V.exact_iff _ _
end Oka.Grauert.Perfect
