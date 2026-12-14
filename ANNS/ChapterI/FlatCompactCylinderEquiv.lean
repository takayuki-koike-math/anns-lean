module

public import ANNS.ChapterI.CylinderCompactHomotopy
public import ANNS.ChapterI.ShiftedCompactQuotient

/-! # I.8.46. The compact-support isomorphism and both representative formulas. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 240000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatCylinder

open Bundle CousinData BundleConnection.Primal FormHomotopy CompactCylinder
set_option synthInstance.maxHeartbeats 550000
set_option synthInstance.maxSize 65536
variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℝ × E)
local notation "Fib" => (Fin r → ℂ)
attribute [local instance] FlatMaps.charts FlatMaps.smooth
local notation "π₀" => (FlatMaps.projection ℝ M)
local notation "C₀" => (Cocycle.pullback c π₀)
local notation "c₀" => (Cocycle.pullback_isFlat c π₀ hc)

open scoped Distributions
open ExteriorDerivative
local notation "D₀" => (product c hc A)
local notation "U₀" => (Set.prod (Ioo (0:ℝ) 1) (univ : Set M))
local notation "S₀" => (supported c hc A univ)
local notation "S₁" => (supported C₀ c₀ D₀ U₀)
local notation "d₀" => (compactD c hc A univ)
local notation "d₁" => (compactD C₀ c₀ D₀ U₀)

instance supportedGroup (V : Set M) (n : ℕ) : AddCommGroup (supported c hc A V n) :=
  (supported c hc A V n).addCommGroup

instance supportedModule (V : Set M) (n : ℕ) : Module ℂ (supported c hc A V n) :=
  (supported c hc A V n).module

open NonnegativeCohomology
variable [T2Space M]

/-- Compact support in U, implemented by smooth forms on the ambient manifold
with support contained in a compact subset of U (extension by zero model). -/
abbrev CompactH (U : Set M) (p : ℕ) :=
  ShiftedCompactQuotient.H (C:=fun n ↦ ↥(supported c hc A U n)) (compactD c hc A U) (compactD_square c hc A U) p

theorem compact_primitive (η : S₁ (p+1)) (hη : d₁ (p+1) η=0) :
    ∃ ζ : S₁ p,d₁ p ζ=η-insertLM c hc A unitKernel p (push c hc A p η) := by
  refine ⟨correction c hc A unitKernel unitKernel_mass η,?_⟩
  have h := compact_homotopy c hc A unitKernel unitKernel_mass η
  rw [hη,correction_zero,add_zero] at h
  exact h

/-- H^(p+1)_c((0,1) × M,π*E) ≃ H^p_c(M,E), with no orientability or
compactness hypothesis on M. -/
def compactCylinderEquiv (p : ℕ) :
    CompactH C₀ c₀ D₀ U₀ (p+1) ≃ₗ[ℂ] CompactH c hc A univ p :=
  ShiftedCompactQuotient.equiv (C:=fun n ↦ ↥(S₀ n)) (D:=fun n ↦ ↥(S₁ n)) d₀ (compactD_square c hc A univ) d₁
    (compactD_square C₀ c₀ D₀ U₀) (push c hc A) (insertLM c hc A unitKernel)
    (fun _ ↦ push_d c hc A) (fun _ ↦ d_insert c hc A unitKernel) (push_d_zero c hc A)
    p (push_insert c hc A unitKernel unitKernel_mass) (compact_primitive c hc A)

theorem compactCylinderEquiv_class (η : cycles (C:=fun n ↦ ↥(S₁ n)) d₁ (p+1)) :
    compactCylinderEquiv c hc A p (ShiftedCompactQuotient.mk (C:=fun n ↦ ↥(S₁ n)) d₁ (compactD_square C₀ c₀ D₀ U₀) (p+1) η)=
      ShiftedCompactQuotient.mk (C:=fun n ↦ ↥(S₀ n)) d₀ (compactD_square c hc A univ) p
        (ShiftedCompactQuotient.lower (C:=fun n ↦ ↥(S₀ n)) (D:=fun n ↦ ↥(S₁ n)) d₀ d₁ (push c hc A) (fun _ ↦ push_d c hc A) p η) := rfl

theorem compactCylinderEquiv_symm_class (α : cycles (C:=fun n ↦ ↥(S₀ n)) d₀ p) :
    (compactCylinderEquiv c hc A p).symm (ShiftedCompactQuotient.mk (C:=fun n ↦ ↥(S₀ n)) d₀ (compactD_square c hc A univ) p α)=
      ShiftedCompactQuotient.mk (C:=fun n ↦ ↥(S₁ n)) d₁ (compactD_square C₀ c₀ D₀ U₀) (p+1)
        (ShiftedCompactQuotient.raise (C:=fun n ↦ ↥(S₀ n)) (D:=fun n ↦ ↥(S₁ n)) d₀ d₁ (insertLM c hc A unitKernel)
          (fun _ ↦ d_insert c hc A unitKernel) p α) := rfl

end ANNS.FlatCylinder
