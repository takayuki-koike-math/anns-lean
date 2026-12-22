module

public import ANNS.ChapterIII.UniformDirFitting

/-! # ANNS III.2.176. Smooth matching across the rim, compact support and the zero integral. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]


namespace Dipole

variable (P : Dipole D p)

open Pole Planar


namespace Fitting

variable {P : Dipole D p} {E : Exterior D.b p P.map}
  (H : Fitting P E) (Q : Probe)


variable [T2Space X]

theorem inner_eq (h : x ≠ p) (he : x ∉ E.B.s) :
    H.testFunction Q =ᶠ[𝓝 x] H.finite Q := by
  have hl : ∀ᶠ y in 𝓝 x,y ∈ E.B.s → H.exterior Q (P.map y) = H.finite Q y := by
    by_cases hm : x ∈ E.L
    · have hr := E.rim x hm h he
      filter_upwards [(P.regular h).continuousAt.eventually
        (Q.first_local E.R (H.offset Q) hr.le)] with y hy hx
      change H.exterior Q (P.map y) = Q.G (H.model y) - _
      rw [H.at_sheet hx]
      exact hy
    filter_upwards [E.compact.isClosed.isOpen_compl.mem_nhds hm] with y hy hx
    exact (hy (E.subset hx)).elim
  filter_upwards [hl,isOpen_ne.mem_nhds h] with y hy hn
  rw [testFunction,ite_eq_right hn]
  exact ite_eq_right_iff.mpr hy

theorem compact : HasCompactSupport (H.testFunction Q) := by
  have hk := (E.compact.union P.source.compact_re).union H.test.compact
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro x hx
  by_contra he
  have hh : x ∉ E.B.s := fun h => he (.inl (.inl (E.subset h)))
  have h₁ : P.principal x = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => he (.inl (.inr h))) |>.eq_of_nhds
  have h₂ : H.v x = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => he (.inr h)) |>.eq_of_nhds
  apply hx
  unfold testFunction
  split
  · rfl
  change Q.G (P.principal x + H.v x - H.a) - Q.G (-H.a) = 0
  simp [h₁,h₂]

theorem admissible : D.Test (H.testFunction Q) := by
  refine ⟨fun x => ?_,H.compact Q⟩
  by_cases h : x = p
  · subst x
    exact (C.const D (0:ℝ)).congr (H.at_pole Q).symm
  by_cases he : x ∈ E.B.s
  · exact ((D.analytic (P.regular h)).comp (Q.first_smooth E.R (H.offset Q)).contDiffAt).congr
      (H.outer_eq Q he).symm
  exact (((H.smooth h).comp Q.smooth_G.contDiffAt).sub (C.const D _)).congr
    (H.inner_eq Q h he).symm

def mass (x : X) := -D.wedge (Q.J ∘ P.imag) (H.testFunction Q) x

theorem zero_integral : Integrable (H.mass Q) D.μ ∧ ∫ x, H.mass Q x ∂D.μ = 0 := by
  have hs (x : X) (hx : x ∈ tsupport (H.testFunction Q)) : D.C (Q.J ∘ P.imag) x := by
    have hn : x ≠ p := fun e => notMem_tsupport_iff_eventuallyEq.mpr (H.at_pole Q)
      (mem_of_eq_of_mem e.symm hx)
    exact (P.imag_smooth hn).comp Q.smooth_J.contDiffAt
  obtain ⟨hi,hz⟩ := stokes (H.admissible Q) hs
  refine ⟨hi.neg,?_⟩
  unfold mass
  rw [integral_neg,hz,neg_zero]

end Fitting

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
