module

public import ANNS.ChapterIII.CurrentPoincareOneOne
public import ANNS.ChapterIII.RealScalarPrimitive

/-! # ANNS III.2.118. Real local potentials in the smooth case -/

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

theorem restrictSmooth_bar (h : V ≤ Ω) (w : Local Ω) :
    restrictSmooth h (barField (barScalar Ω) w) =
      barField (barScalar V) (restrictSmooth h w) := by
  apply evaluate_ext
  intro z hz
  rw [evaluate_restrict h _ hz,evaluate_bar,evaluate_bar,evaluate_restrict h _ hz]

theorem lemma_2_118_smooth {w : Field (Scalar Ω) n}
    (hx : x ∈ Ω) (ht : w ∈ forms (Scalar Ω) n 1 1)
    (hc : d (direction Ω) w = 0) (hr : barField (barScalar Ω) w = w) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ h : V ≤ Ω,
      ∃ f : Scalar V,barScalar V f = f ∧ restrictSmooth h w = Complex.I •
        derivative (direction V) .hol (derivative (direction V) .anti (f ⊗ₜ[ℂ] (1 : Alg n))) := by
  obtain ⟨U,hxU,i,u,hu,v,hv,e⟩ := primitive_smooth hx ht hc
  obtain ⟨h₁,h₂,he⟩ := (split_exact (w := restrictSmooth i w) (direction U) hu hv
    (map_coefficients (regionMap i) ht)).mp e
  have hb : derivative (direction U) .anti (barField (barScalar U) u) = 0 := by
    have q := barField_derivative (barScalar_direction U) .hol u
    rw [h₁,map_zero] at q
    exact q.symm
  obtain ⟨V,hxV,k,solve⟩ := smooth_local_exact hxU
  obtain ⟨a,ha,ea⟩ := solve (q := 0) _ (bar_degree (barScalar U) hu) hb
  obtain ⟨z,hz,ez⟩ := solve (q := 0) _ hv h₂
  rw [restrictSmooth_bar] at ea
  refine ⟨V,hxV,k.trans i,from_primitives (direction_comm V) (barScalar_direction V)
    (fun _ ↦ cbar_twice _) ?_ ?_ ha hz ea ez⟩
  · have eq : restrictSmooth k (restrictSmooth i w) = restrictSmooth (k.trans i) w := (smoothComplex n).restrict_trans k i w
    rw [← eq,he,map_add]
    exact congrArg₂ (· + ·) (restrict_onForms k .anti u) (restrict_onForms k .hol v)
  rw [← restrictSmooth_bar,hr]

end Potentials

end ANNS.ChapterIII.LocalDolbeault
