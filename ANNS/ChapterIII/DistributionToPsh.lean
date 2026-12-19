module

public import ANNS.ChapterIII.RealLocalDistribution
public import ANNS.ChapterIII.IntegrableHessian
public import ANNS.ChapterIII.MeanRigidity

/-! # ANNS III.2.118. From a positive complex Hessian to a plurisubharmonic representative -/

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

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable (T : Current Ω) (χ : Test Ω) {s t r : ℝ} {g : H n → ℝ}

open Plurisubharmonic.PotentialCurrent Positivity Hypersurface
variable {T χ} {i : V ≤ Ω}

theorem Matches.positive (hg : Matches T i g) (ht : TracePositive T) :
    nonnegativeTrace V g := by
  intro v ψ hp
  let φ : RTest Ω := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,ψ.tsupport_subset.trans i⟩
  have he : (TestFunction.monoCLM ℂ (complexify V (realTrace v ψ)) : Test Ω) =
      contractTest v (complexify Ω φ) := by
    apply TestFunction.ext
    intro z
    rw [extend_eq i,complexify_eval,realTrace_apply,contract_real]
    rfl
  have hv := hg (realTrace v ψ)
  change (T (TestFunction.monoCLM ℂ (complexify V (realTrace v ψ)))).re = _ at hv
  rw [he] at hv
  simp only [realTrace_apply] at hv
  exact (ht v φ hp).trans_eq hv

theorem of_rep {u : H n → WithBot ℝ} (hg : RepOn V g u) :
    Potential V u ∧ realValue u =ᵐ[MeasureTheory.volume.restrict (V : Set (H n))] g := by
  have h : ∀ᵐ z ∂MeasureTheory.volume.restrict (V : Set (H n)),u z ≠ ⊥ := by
    filter_upwards [hg.ae] with z hz
    rw [hz]
    exact WithBot.coe_ne_bot
  refine ⟨of_dense hg.psh (dense_finite V.isOpen h),?_⟩
  filter_upwards [hg.ae] with z hz
  simp [realValue,Plane.ofReal,hz]

theorem as_psh (ht : TracePositive T) (h : barCurrent Ω T = T) (a : Patch x r χ) :
    ∃ u, Potential (disk x r) u ∧
      restrictScalar a.small T = Bidegree.regular MeasureTheory.volume (disk x r)
        (lift (realValue u)) := by
  obtain ⟨g,hi,hg⟩ := matches_limit ht a
  have hl : L1 (disk x r) g := hi.locallyIntegrable.locallyIntegrableOn _
  obtain ⟨u,hu⟩ := (weak_iff hl).mp (hg.positive ht)
  obtain ⟨hp,he⟩ := of_rep hu
  refine ⟨u,hp,?_⟩
  rw [hg.regular hi h]
  apply ContinuousLinearMap.ext
  intro φ
  rw [regular_integral hl,regular_integral hp.integrable]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [lift,lift,hz]

theorem difference_smooth {u v : H n → WithBot ℝ} (hu : Potential Ω u)
    (hv : Potential Ω v) (he : current Ω u = current Ω v) :
    ∃ f : H n → ℝ,ContDiffOn ℝ ∞ f Ω ∧ Pluriharmonic.On Ω (lift f) ∧
      EqOn u (v + Plane.ofReal f) Ω := by
  obtain ⟨f,hf,e⟩ := (current_eq hu hv).mp he
  exact ⟨f,fun z hz ↦ (Complex.reCLM.contDiff.contDiffWithinAt.comp z
    (hf.smooth Ω.isOpen z hz) (mapsTo_univ _ _)),hf,e⟩

end Regularization

end ANNS.ChapterIII.LocalDolbeault
