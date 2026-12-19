module

public import ANNS.ChapterIII.CurrentPoincareOneOne
public import ANNS.ChapterIII.RealScalarPrimitive

/-! # ANNS III.2.118. Real local potentials in the current case -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent WithFrame Connection
open TensorProduct

namespace Potentials

theorem lemma_2_118_current {w : Field (Current Ω) n}
    (hx : x ∈ Ω) (ht : w ∈ forms (Current Ω) n 1 1)
    (hc : d (currentDirection Ω) w = 0) (hr : barField (barCurrent Ω) w = w) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ h : V ≤ Ω,
      ∃ f : Current V,barCurrent V f = f ∧ restrict h w = Complex.I •
        derivative (currentDirection V) .hol (derivative (currentDirection V) .anti (f ⊗ₜ[ℂ] (1 : Alg n))) := by
  obtain ⟨U,hxU,i,u,hu,v,hv,e⟩ := primitive_current hx ht hc
  obtain ⟨h₁,h₂,he⟩ := (split_exact (w := restrict i w) (currentDirection U) hu hv
    (map_coefficients (restrictScalar i) ht)).mp e
  have hb : derivative (currentDirection U) .anti (barField (barCurrent U) u) = 0 := by
    have q := barField_derivative (barCurrent_direction U) .hol u
    rw [h₁,map_zero] at q
    exact q.symm
  obtain ⟨V,hxV,k,solve⟩ := current_local_exact hxU
  obtain ⟨a,ha,ea⟩ := solve (q := 0) _ (bar_degree (barCurrent U) hu) hb
  obtain ⟨z,hz,ez⟩ := solve (q := 0) _ hv h₂
  rw [restrict_bar] at ea
  refine ⟨V,hxV,k.trans i,from_primitives (current_comm V) (barCurrent_direction V)
    (fun _ ↦ current_twice _) ?_ ?_ ha hz ea ez⟩
  · have eq : restrict k (restrict i w) = restrict (k.trans i) w := (distributionComplex n).restrict_trans k i w
    rw [← eq,he,map_add]
    exact congrArg₂ (· + ·) (restriction_commutes k .anti u) (restriction_commutes k .hol v)
  rw [← restrict_bar,hr]

end Potentials

end ANNS.ChapterIII.LocalDolbeault
