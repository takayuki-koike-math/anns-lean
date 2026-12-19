module

public import ANNS.ChapterIII.IntegrableHessian

/-! # ANNS III.2.112. Extending a smooth local weight over a compact test window -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

open Jacobian Transport

theorem smooth_window (hf : ContDiffOn ℝ ∞ f Ω)
    {K : Set (H n)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ g,ContDiff ℝ ∞ g ∧ ∀ x ∈ K,g =ᶠ[𝓝 x] f := by
  obtain ⟨D,hd,hi,ho⟩ := exists_compact_between hk Ω.isOpen hs
  obtain ⟨χ,_,hχ⟩ := bump hd ho
  refine ⟨fun x ↦ χ x * f x,contDiff_iff_contDiffAt.mpr (fun x ↦ ?_),fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ Ω
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (Ω.isOpen.mem_nhds hx))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hn : x ∉ tsupport χ := fun hy ↦ hx (χ.tsupport_subset hy)
    filter_upwards [isClosed_tsupport χ |>.isOpen_compl |>.mem_nhds hn] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  filter_upwards [isOpen_interior.mem_nhds (hi hx)] with y hy
  rw [hχ _ (interior_subset hy),one_mul]

theorem same_hessian (he : f =ᶠ[𝓝 x] g) :
    Levi.hessian (lift f) x = Levi.hessian (lift g) x := by
  have hh : lift f =ᶠ[𝓝 x] lift g := he.mono fun y hy ↦ by simp [lift,hy]
  exact Matrix.ext fun i j ↦ Levi.levi_congr hh _ _

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
