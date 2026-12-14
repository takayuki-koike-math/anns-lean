module

public import ANNS.ChapterI.GreeneOrthonormal
public import ANNS.ChapterI.ExteriorHermitianBilinear

/-! # The flat unit line and the pointwise Hermitian form on exterior powers
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


abbrev Line (M : Type*) := Trivial M (Fin 1 → ℂ)

variable (n M) in
abbrev Centers := SmoothBundle.AdaptedCenters (E := Chart n) (Fin 1 → ℂ) (Line M)

variable (n) in
abbrev Alt (p : ℕ) (x : M) := DualFormBundle.Fiber (E := Chart n) (Line M) (Fin p) x

variable (n) in
def basisAt (x : M) : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ,Chart n) x) := by
  let S := inverseTangentEquiv (chartAt (Chart n) x) (chart_mem_maximalAtlas x)
    ((chartAt (Chart n) x).map_source (mem_chart_source _ _))
  have hr := S.toLinearEquiv.finrank_eq
  rw [(chartAt (Chart n) x).left_inv (mem_chart_source _ _)] at hr
  have he : finrank ℝ (TangentSpace 𝓘(ℝ,Chart n) x) = n := hr.symm.trans (by simp [Chart])
  exact (stdOrthonormalBasis ℝ _).reindex (finCongr he)

variable (n) in
def scalar (p : ℕ) (x : M) :
    Alt n p x ≃L[ℂ] (TangentSpace 𝓘(ℝ,Chart n) x [⋀^Fin p]→L[ℝ] ℂ) :=
  scalarFormEquiv _ _

variable (n) in
def pairAt (x : M) (u v : Alt n p x) :=
  coefficientPair (basisAt n x).toBasis p (scalar n p x v) (scalar n p x u)

variable (n) in
@[instance_reducible]
def core (p : ℕ) (x : M) : InnerProductSpace.Core ℂ (Alt n p x) where
  inner := pairAt n x
  conj_inner_symm u v := coefficientPair_conj_symm _ _ _ _
  re_inner_nonneg u := coefficientPair_self_nonneg _ _ _
  add_left u v w := by simp only [pairAt,map_add,coefficientPair_add_right]
  smul_left v w r := by simp only [pairAt,map_smul,coefficientPair_smul_right]
  definite v h := by
    have hz := (coefficientPair_self_eq_zero (basisAt n x).toBasis p (scalar n p x v)).mp h
    exact (map_eq_zero_iff _ (scalar n p x).injective).mp hz


end FlatLine

end ANNS.GreeneWu
