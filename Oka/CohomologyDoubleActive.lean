module

public import Oka.CohomologyDoubleExact
public import Oka.CohomologyDoubleSpecialize

/-! Compact tridegree bounds for the second homology and a common constructible support table. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

def support (f : X ⟶ Y) (A : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d) (y : Y) : Set (τ × ι × ℕ) :=
  {e | sizes f A y e.1 e.2.1 e.2.2 ≠ 0}

variable (t : ProperFamily f A.X)
include t

theorem support_stratified : Stratified Y (support f A) :=
  (stratified t).map (fun h => {e : τ × ι × ℕ | h e.1 e.2.1 e.2.2 ≠ 0})

theorem sizes_le (y : Y) (p : τ) (r : ι) (q : ℕ) :
    sizes f A y p r q ≤ dimension f ((A.X p).X r) q y := by
  have m := (t.term p).coherent r
  have h := (t.term p).proper r
  have e := balance t y p r q
  have a := FibreMap.homology_balance ((A.X p).sc r) h m y q
  have b := nullity ((A.X p).sc r).g h m y q
  exact (Nat.le_add_right _ _).trans (((Nat.le_add_right _ _).trans_eq e).trans
    (((Nat.le_add_right _ _).trans_eq a).trans ((Nat.le_add_left _ _).trans_eq b)))

theorem support_compact {U : Set Y} (h : IsCompact U) :
    (⋃ y ∈ U, support f A y).Finite := by
  refine (t.active_compact h).subset ?_
  intro e v
  obtain ⟨y,a,w⟩ := mem_iUnion₂.mp v
  exact mem_iUnion₂.mpr ⟨y,a,fun b => w
    (Nat.eq_zero_of_le_zero ((sizes_le t y e.1 e.2.1 e.2.2).trans_eq b))⟩

theorem support_finite (y : Y) : (support f A y).Finite :=
  (support_compact t (isCompact_singleton (x := y))).subset fun _ h => mem_iUnion₂.mpr ⟨y,rfl,h⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Double
