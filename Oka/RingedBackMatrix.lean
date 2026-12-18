module

public import Oka.RingedBackGeneration
public import Oka.RingedBackRelators

/-! Local presentations pull back by applying the structure morphism to each entry of the matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule Stein.Thickening LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {A : Functions X} {B : Functions Y}
variable (T : Thickening R A) (D : Thickening S B)
open StalkRing
open scoped TensorProduct
variable {I J : Type} [Fintype I] [Fintype J]
variable {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

def matrixOver (t : J → Row S I V) : J → Row R I (pre f V) :=
  fun j i => pull σ V (t j i)

omit [Fintype I] [Fintype J] in
theorem matrix_germs (t : J → Row S I V) (hx : x ∈ pre f V) :
    rows (matrixOver σ t) hx =
      fun j i => scalar σ x (rows t (show f x ∈ V from hx) j i) :=
  funext fun j => funext fun i => (scalar_germ σ x (show f x ∈ V from hx) (t j i)).symm

theorem relators_over (h : Generates M s) (e : Relators s i t)
    (l : ∀ x ∈ pre f V, Function.Injective (IdealOver.tensor σ c d x v T D)) :
    Relators (columnsOver σ v s) (pre_le f i) (matrixOver σ t) := by
  apply (LocalRank.relators_iff d).mpr
  intro y hy
  let _ := ring T y
  let _ := ring D (f y)
  let _ := structureAt c M (f y)
  let _ := structureAt d N y
  dsimp only [PresentsAt,combine]
  rw [matrix_germs σ y t hy,columns_germs σ c d y v]
  exact ScalarRows.relations (stalkMap σ c d y v) _ _
    (combine_onto (f := f) c y h (i hy)) ((LocalRank.relators_iff c).mp e (f y) hy) (l y hy)
end Oka.Grauert.Ringed
