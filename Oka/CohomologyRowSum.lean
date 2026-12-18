module

public import Oka.CohomologyRowFormula
public import Oka.SupportBoundarySupport
public import Oka.CoherentExtensions
public import Oka.FibreCohomologyBundleExact

/-! Binary sums of coherent coefficients with proper support, even for a map that is not proper globally. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {M N : SheafOfModules.{0} X.R}
variable {S T' : ShortComplex (SheafOfModules.{0} X.R)}

abbrev sumRow (M N : SheafOfModules.{0} X.R) :=
  ShortComplex.mk (biprod.inl : M ⟶ M ⊞ N) biprod.snd biprod.inl_snd

theorem short_sum (M N : SheafOfModules.{0} X.R) : (sumRow M N).ShortExact :=
  let s : (sumRow M N).Splitting :=
    ⟨biprod.fst,biprod.inr,biprod.inl_fst,biprod.inr_snd,biprod.total⟩
  s.shortExact

theorem proper_sum (h : ProperSupport f.base M) (l : ProperSupport f.base N) :
    ProperSupport f.base (M ⊞ N) :=
  (SupportTrace.proper_iff (short_sum M N)).mpr ⟨h,l⟩

theorem coherent_sum (m : Coherent X.R M) (n : Coherent X.R N) :
    Coherent X.R (M ⊞ N) :=
  coherent_extension (short_sum M N) m n

theorem finite_sum (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ProperSupport f.base N) (n : Coherent X.R N) (q : ℕ) (y : Y) :
    FiniteDimensional ℂ ↥((functor f q y).obj (M ⊞ N)) :=
  fibre_finite f (M ⊞ N) q y (proper_sum h l) (coherent_sum m n)
end Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
