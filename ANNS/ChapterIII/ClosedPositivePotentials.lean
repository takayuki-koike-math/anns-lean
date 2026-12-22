module

public import ANNS.ChapterIII.DistributionToPsh

/-! # ANNS III.2.118. The local ∂∂̄ lemma for semipositive currents, including dimension zero -/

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

open Plurisubharmonic.PotentialCurrent Positivity Hypersurface MeasureCoefficients
open scoped ComplexOrder

variable {S : Field (Current Ω) n}

theorem positive_restriction (hn : 1 ≤ n) (i : V ≤ Ω)
    (hs : S ∈ forms (Current Ω) n 1 1) (hp : NonnegativeTests (n-1) S) :
    NonnegativeTests (n-1) (restrict i S) := by
  let A := oneline S
  let B := Matrix.of fun j k ↦ restrictScalar i (A j k)
  have h : matrixCurrent singleRow A = S := oneline_recover hs
  have e : restrict i S = matrixCurrent singleRow B := by
    rw [← h]
    simp only [Plurisubharmonic.PotentialCurrent.restrict,matrixCurrent,map_sum,
      TensorProduct.map_tmul,LinearMap.id_apply,B,Matrix.of_apply]
  rw [← h,nonnegative_iff (Positivity.split hn),semipositive_iff hn] at hp
  rw [e,nonnegative_iff (Positivity.split hn),semipositive_iff hn]
  intro v φ hv
  let ψ : RTest Ω := ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans i⟩
  have he : (TestFunction.monoCLM ℂ (complexify V φ) : Test Ω) = complexify Ω ψ := by
    apply TestFunction.ext
    intro z
    rw [extend_eq i]
    rfl
  have hb : matrixOf B (complexify V φ) = matrixOf A (complexify Ω ψ) := by
    apply Matrix.ext
    intro j k
    change A j k (TestFunction.monoCLM ℂ (complexify V φ)) = A j k _
    rw [he]
  rw [hb]
  exact hp v ψ hv

theorem vacuous_trace (hn : n = 0) : TracePositive T := by
  subst n
  intro v φ _
  rw [← entry_value]
  simp [value]

theorem lemma_2_118_psh (hx : x ∈ Ω) (hs : ClosedPositive S) :
    ∃ V : Opens (H n), x ∈ V ∧ ∃ i : V ≤ Ω,
      ∃ u : H n → WithBot ℝ, Potential V u ∧ restrict i S = current V u := by
  obtain ⟨U,hxU,i,T,hT,e⟩ := Potentials.lemma_2_118_current hx hs.type hs.closed hs.real
  have ht : TracePositive T := by
    by_cases hn : 1 ≤ n
    · apply positive_trace T hn
      rw [← e]
      exact positive_restriction hn i hs.type hs.positive
    exact vacuous_trace T (by omega)
  obtain ⟨r,χ,a⟩ := patch_exists hxU
  obtain ⟨u,hu,hr⟩ := as_psh ht hT a
  refine ⟨disk x r,mem_ball_self a.pos,a.small.trans i,u,hu,?_⟩
  have h : restrict a.small (restrict i S) = restrict (a.small.trans i) S :=
    (distributionComplex n).restrict_trans a.small i S
  rw [← h,e]
  change restrict _ (Complex.I • onCurrents U .hol (onCurrents U .anti _)) = _
  rw [map_smul,restriction_commutes,restriction_commutes,
    Plurisubharmonic.PotentialCurrent.restrict,TensorProduct.map_tmul,hr]
  rfl

end Regularization

end ANNS.ChapterIII.LocalDolbeault
