module

public import Oka.HyperPrefixSupportStep

/-! Each support point of a cohomology sheaf of a brutal prefix or of the full hyperdirect image comes from a term on the same total diagonal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 118000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {y : Y} (m n : ℤ)

theorem empty_prefix_off (l : ℤ) [K.obj.IsStrictlyGE l] (e : m < l) :
    y ∉ moduleSupport (originalGroup f (prefixTo K m) n) :=
  (off_test Y.R y).zero ((directCoh f.lift.σ n).map_isZero (prefix_zero K m l e))

theorem prefix_off (l : ℤ) [K.obj.IsStrictlyGE l]
    (z : ∀ i, l ≤ i → i ≤ m → ∀ q : ℕ, i + q = n →
      y ∉ moduleSupport ((image f q).obj (K.obj.X i))) :
    y ∉ moduleSupport (originalGroup f (prefixTo K m) n) := by
  induction m using Int.inductionOn' (b := l-1) with
  | zero => exact empty_prefix_off f K _ n l (by omega)
  | succ i h ih =>
    apply prefix_off_step f K (i+1) n (z _ (by omega) le_rfl)
    simpa using ih (fun j b e => z j b (by omega))
  | pred i h _ => exact empty_prefix_off f K _ n l (by omega)

theorem prefix_witness (e : y ∈ moduleSupport (originalGroup f (prefixTo K m) n)) :
    ∃ (i : ℤ) (q : ℕ), i ≤ m ∧ i + q = n ∧
      y ∈ moduleSupport ((image f q).obj (K.obj.X i)) := by
  obtain ⟨l,h⟩ := K.property
  by_contra z
  exact prefix_off f K m n l (fun i _ v q w c => z ⟨i,q,v,w,c⟩) e

theorem term_witness (e : y ∈ moduleSupport (originalGroup f K n)) :
    ∃ (i : ℤ) (q : ℕ), i + q = n ∧ y ∈ moduleSupport ((image f q).obj (K.obj.X i)) := by
  rw [Locality.support_iso (prefixIso f K (n+1) n (by omega))] at e
  obtain ⟨i,q,_,u,v⟩ := prefix_witness f K _ _ e
  exact ⟨i,q,u,v⟩
end Oka.Grauert.AnalyticSpace.Cohomology
