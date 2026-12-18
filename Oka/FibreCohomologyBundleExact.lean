module

public import Oka.FibreCohomologyBundleHomology
public import Oka.GenericCohomologyConnectedSupport

/-! Vanishing of the homology bundle detects exactness on all fibres or just one on a connected piece. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {u : M ⟶ N}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {S : ShortComplex (SheafOfModules.{0} X.R)}

theorem moduleCat_zero (C : ShortComplex (ModuleCat.{0} ℂ)) [FiniteDimensional ℂ ↥C.X₂] :
    Module.finrank ℂ ↥C.homology = 0 ↔ C.Exact := by
  have : FiniteDimensional ℂ ↥C.moduleCatLeftHomologyData.H := by
    change FiniteDimensional ℂ (↥(LinearMap.ker C.g.hom) ⧸ LinearMap.range C.moduleCatToCycles)
    infer_instance
  have : FiniteDimensional ℂ ↥C.homology :=
    C.moduleCatHomologyIso.toLinearEquiv.symm.finiteDimensional
  rw [C.exact_iff_isZero_homology,ModuleCat.isZero_iff_subsingleton,Module.finrank_zero_iff]

theorem homology_zero (S : ShortComplex (SheafOfModules.{0} X.R))
    (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂) (y : Y) (q : ℕ) :
    homologyDimension f S y q = 0 ↔ (S.map (functor f q y)).Exact := by
  have : FiniteDimensional ℂ ↥(S.map (functor f q y)).X₂ := fibre_finite f S.X₂ q y l n
  exact moduleCat_zero (S.map (functor f q y))

variable (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
variable (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
variable (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
include h m l n p c
variable (a : AdaptedComplex f S k) (s : IsPullback j g f k)
variable (t : ∀ z : Z, IsReduced (Z.LocalRing z))
include a s t

theorem AdaptedComplex.off (q : ℕ) (z : Z) :
    z ∉ moduleSupport (directComplex j g S q).homology ↔
      (S.map (functor f q (k.base z))).Exact := by
  rw [← homology_zero S l n,← a.rank h m l n p c s t]
  exact (LocalRank.size_zero Z.T Z.scalars _ z Z.atlas (RingHom.ext Z.reduce_constant)
    (a.free h m l n p c s t q).coherent.1).symm

theorem AdaptedComplex.exact_iff (q : ℕ) :
    (directComplex j g S q).Exact ↔ ∀ z : Z, (S.map (functor f q (k.base z))).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology,Leray.zero_support]
  exact ⟨fun u z => (a.off h m l n p c s t q z).mp (by rw [u]; exact notMem_empty _),
    fun u => eq_empty_of_forall_notMem fun z => (a.off h m l n p c s t q z).mpr (u z)⟩

theorem AdaptedComplex.connected_exact [PreconnectedSpace Z] (q : ℕ) (z : Z) :
    (directComplex j g S q).Exact ↔ (S.map (functor f q (k.base z))).Exact := by
  rw [a.exact_iff h m l n p c s t]
  refine ⟨fun e => e z,fun e w => (homology_zero S l n _ q).mp ?_⟩
  rw [← a.rank h m l n p c s t]
  exact ((a.free h m l n p c s t q).locally_constant.apply_eq_of_preconnectedSpace w z).trans
    ((a.rank h m l n p c s t q z).trans ((homology_zero S l n _ q).mpr e))
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
