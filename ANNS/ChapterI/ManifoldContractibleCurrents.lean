module

public import ANNS.ChapterI.ManifoldDualHomotopy
public import ANNS.ChapterI.ManifoldSmoothContraction
public import ANNS.ChapterI.ManifoldCurrentDuality

/-! # Explicit primitives for compact currents on a smoothly contractible manifold

The actual continuous form homotopy is transposed. The resulting primitive
is a genuine continuous functional, with the ANNS current differential sign.
This concerns compact currents (duals of all smooth forms), not the local
Poincare lemma for arbitrary currents on test-form LF spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ManifoldHomotopy
open ManifoldExteriorDerivative ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (H : Data (E := E) (M := M) (V := E) (N := M)) (a : M)
    (h0 : (fun x ↦ H.map (0,x))=fun _ ↦ a) (h1 : (fun x ↦ H.map (1,x))=id) {p : ℕ}

include h1 in
theorem dual_atTime_identity (T : StrongDual ℂ (SmoothForms (m := p) A)) :
    Distribution.extend (atTime A A H 1 right_mem_uIcc) T=T := by
  apply ContinuousLinearMap.ext
  intro η
  change T (atTime A A H 1 right_mem_uIcc η)=T η
  rw [atTime_identity A H h1]

include h0 in
theorem dual_atTime_constant_positive (T : StrongDual ℂ (SmoothForms (m := p+1) A)) :
    Distribution.extend (atTime A A H 0 left_mem_uIcc) T=0 := by
  apply ContinuousLinearMap.ext
  intro η
  change T (atTime A A H 0 left_mem_uIcc η)=0
  rw [atTime_constant_positive A H a h0,map_zero]

include h0 h1 in
theorem dual_contraction_primitive (T : StrongDual ℂ (SmoothForms (m := p+1) A))
    (hT : Distribution.extend (smoothDCLM (p := p) A) T=0) :
    Distribution.extend (smoothDCLM (p := p+1) A) (dualOperator A A H T)=T := by
  rw [dual_closed_homotopy A A H T hT,dual_atTime_identity A H h1,
    dual_atTime_constant_positive A H a h0]
  apply ContinuousLinearMap.ext
  intro η
  change T η-0=T η
  exact sub_zero _

include h0 h1 in
theorem compactCurrent_primitive (q : ℕ) (T : StrongDual ℂ (SmoothForms (m := p+1) A))
    (hT : compactCurrentD (p := p) A (q+1) T=0) :
    ∃ S : StrongDual ℂ (SmoothForms (m := p+2) A),compactCurrentD (p := p+1) A q S=T := by
  have hclosed : Distribution.extend (smoothDCLM (p := p) A) T=0 := by
    have hm : T ∈ TopologicalCohomology.signedCycles (smoothDCLM (p := p) A) ((-1 : ℂ)^(q+2)) := hT
    rw [TopologicalCohomology.signedCycles_eq _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))] at hm
    exact hm
  have he := dual_contraction_primitive A H a h0 h1 T hclosed
  let s : ℂ := (-1)^(q+1)
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨s⁻¹ • dualOperator A A H T,?_⟩
  apply ContinuousLinearMap.ext
  intro η
  change s*(s⁻¹*(dualOperator A A H T (smoothD A η)))=T η
  rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul]
  exact congrArg (fun L : StrongDual ℂ (SmoothForms (m := p+1) A) ↦ L η) he

include h0 h1 in
theorem compactCurrent_cohomology_subsingleton (q : ℕ) :
    Subsingleton (ManifoldCompactCurrent.Cohomology A p q) := by
  have he : ∀ z : ManifoldCompactCurrent.Cohomology A p q,z=0 := by
    intro z
    refine Quotient.inductionOn z ?_
    intro T
    obtain ⟨S,hS⟩ := compactCurrent_primitive A H a h0 h1 q T.val T.property
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨S,Subtype.ext hS⟩
  exact ⟨fun x y ↦ (he x).trans (he y).symm⟩

end ANNS.ManifoldHomotopy
