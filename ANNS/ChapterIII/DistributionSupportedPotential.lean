module

public import ANNS.ChapterIII.DistributionSupport
public import ANNS.ChapterIII.DistributionPotential

/-! # ANNS III.2.146. Compact support of the two transgressions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Compact

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

variable (P : Presentation A V r)


open DivisorMetric (potential)
open Hypersurface (lift)

theorem potential_zero {f : H n → ℝ} (hf : L1 Ω f) (he : ∀ z ∈ Ω, f z = 0) :
    potential Ω f = 0 := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [potential,regular_integral hf,zero_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  simp [lift,he z hz]

theorem primitive_support {u : X → ℝ} (hu : Integrable P u) (hc : HasCompactSupport u) :
    primitive hu ∈ dist P 1 := by
  refine ⟨tsupport u,hc,fun a ha => ?_⟩
  change dc (currentDirection a.domain) (potential a.domain (u ∘ a.e.symm) ⊗ₜ[ℂ] 1) = 0
  have e : ∀ z ∈ a.domain,(u ∘ a.e.symm) z = 0 := by
    intro z hz
    change u (a.e.symm z) = 0
    exact image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp ha (a.from_domain hz))
  rw [potential_zero (hu a) e,TensorProduct.zero_tmul,map_zero]

variable [TopologicalSpace (TotalSpace (H 1) V)] {Q : Presentation A V 1} (g g' : Q.Metric)

theorem primitive_smooth (hc : HasCompactSupport (g.ψ g')) :
    g.realPrimitive g' ⊤ ∈ smooth Q 1 := by
  refine ⟨tsupport (g.ψ g'),hc,fun a ha => ?_⟩
  have he : (g.complex_psi g' ⊤).read ⟨a,le_top⟩ = 0 := by
    apply scalar_ext
    intro z hz
    rw [SmoothOn.read_eq _ _ hz,
      image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp ha (a.from_domain hz)),
      Complex.ofReal_zero]
    rfl
  change dc (direction a.domain)
    (Bidegree.WithFrame.Connection.scalar a.domain ((g.complex_psi g' ⊤).read ⟨a,le_top⟩)) = 0
  rw [he,map_zero,map_zero]

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Compact