module

public import ANNS.ChapterIII.LelongLevelClosed
public import ANNS.ChapterIII.ScaledPotential
public import ANNS.ChapterIII.RestrictCoefficientCurrent

/-! # ANNS III.2.102. Potentials of a current germ and their logarithmic rates -/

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


open LelongNumber
variable {S T : CoeffCurrent Ω}

theorem restrict_self (S : CoeffCurrent Ω) : restrict le_rfl S = S := by
  induction S using TensorProduct.inductionOn with
  | tmul T a =>
    have he : restrictScalar le_rfl T = T := by
      apply ContinuousLinearMap.ext
      intro φ
      change T (TestFunction.monoCLM ℂ φ) = _
      exact congrArg T (TestFunction.ext (congrFun (extend_eq le_rfl φ)))
    rw [restrict,TensorProduct.map_tmul,he,LinearMap.id_apply]
  | add a b ha hb => rw [map_add,ha,hb]

theorem restrict_trans (hi : V ≤ U) (hj : U ≤ Ω) (S : CoeffCurrent Ω) :
    restrict hi (restrict hj S) = restrict (hi.trans hj) S := by
  induction S using TensorProduct.inductionOn with
  | tmul T a =>
    have he : restrictScalar hi (restrictScalar hj T) = restrictScalar (hi.trans hj) T := by
      apply ContinuousLinearMap.ext
      intro φ
      change T (TestFunction.monoCLM ℂ (TestFunction.monoCLM ℂ φ : Test U)) =
        T (TestFunction.monoCLM ℂ φ)
      apply congrArg T
      apply TestFunction.ext
      intro z
      rw [extend_eq hj,extend_eq hi,extend_eq (hi.trans hj)]
    rw [restrict,restrict,restrict,TensorProduct.map_tmul,TensorProduct.map_tmul,he,
      TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.id_apply]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

def HasAt (S : CoeffCurrent Ω) (u : H n → WithBot ℝ) (x : H n) : Prop :=
  ∃ V : Opens (H n),∃ hi : V ≤ Ω,x ∈ V ∧ HasPotential (restrict hi S) u

theorem HasPotential.atPoint (hs : HasPotential S u) (hx : x ∈ Ω) : HasAt S u x :=
  ⟨Ω,le_rfl,hx,by rw [restrict_self]; exact hs⟩

theorem HasAt.near (hs : HasAt S u x) : ∀ᶠ y in 𝓝 x,HasAt S u y := by
  obtain ⟨V,hi,hx,hv⟩ := hs
  exact (V.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨V,hi,hy,hv⟩

theorem Potential.valid (hu : Potential Ω u) (hx : x ∈ Ω) : Valid u x :=
  ⟨_,Ω.isOpen,hx,hu.psh,hu.dense⟩

theorem HasAt.valid (hs : HasAt S u x) : Valid u x := by
  obtain ⟨_,_,hx,hu,_⟩ := hs
  exact hu.valid hx

theorem HasAt.invariant (hs : HasAt S u x) (ht : HasAt S v x) :
    number u x = number v x := by
  obtain ⟨U,hi,hx,hu,he⟩ := hs
  obtain ⟨V,hj,hy,hv,hf⟩ := ht
  have he' : current (U ⊓ V) u = current (U ⊓ V) v := by
    rw [← restrict_current inf_le_left hu,← restrict_current inf_le_right hv,← he,← hf,
      restrict_trans,restrict_trans]
  obtain ⟨r,hr,h⟩ := (current_eq (hu.mono inf_le_left) (hv.mono inf_le_right)).mp he'
  have hc : ContinuousAt r x :=
    Complex.continuous_re.continuousAt.comp (hr x ⟨hx,hy⟩).1.continuousAt
  exact continuous_shift hc (((U ⊓ V).isOpen.eventually_mem ⟨hx,hy⟩).mono fun _ hz ↦ h hz)

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
