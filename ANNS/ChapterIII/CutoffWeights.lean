module

public import ANNS.ChapterIII.CutoffStrongLimit
public import ANNS.ChapterIII.DefectAtFixedStage

/-! # ANNS III.2.113. Localized errors and the complementary mass of an exhaustion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

open DisplayProbe DisplayProbe.ChernPart

def localized (c : Cutoff P) (w : X → ℝ) (x : X) : ℝ := c.val x ^ 2 * w x

theorem cutoff_continuous (c : Cutoff P) : Continuous c.val :=
  Complex.continuous_re.comp (scalar_continuous c.smooth)

theorem localized_bound {w : ℕ → X → ℝ} {m : X → ℝ} (hc : ∀ i, Continuous (w i))
    (hn : ∀ i x,0 ≤ w i x) (hm : Continuous m) (hb : ∀ i x,w i x ≤ m x) (c : Cutoff P) :
    ∃ M : ℝ,∀ i,WindowBound (localized c (w i)) M := by
  have hs : HasCompactSupport (localized c m) :=
    (c.compact.comp_left (g := fun t ↦ t ^ 2) (by norm_num)).mul_right
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous (((cutoff_continuous c).pow 2).mul hm)
  refine ⟨max M 0,fun i ↦ ⟨((cutoff_continuous c).pow 2).mul (hc i),
    fun x ↦ mul_nonneg (sq_nonneg _) (hn i x),fun x ↦ ?_,le_max_right _ _⟩⟩
  exact (mul_le_mul_of_nonneg_left (hb i x) (sq_nonneg (c.val x))).trans
    (((le_abs_self _).trans (hM x)).trans (le_max_left _ _))

variable (E : Exhaustion g P)

def tailWeight (i : ℕ) (x : X) : ℝ := (1 - (E.terms i).val x) ^ 2

theorem tail_bound (i : ℕ) : WindowBound (tailWeight g E i) 1 := by
  refine ⟨(continuous_const.sub (cutoff_continuous _)).pow 2,
    fun _ ↦ sq_nonneg _,fun x ↦ ?_,zero_le_one⟩
  have hx := E.unit i x
  unfold tailWeight
  nlinarith [hx.1,hx.2]

theorem tail_zero (x : X) : Tendsto (fun i ↦ tailWeight g E i x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [E.exhaust {x} isCompact_singleton] with i hi
  simp only [tailWeight,hi x (mem_singleton x),sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
def tailMass (m : X → ℝ) (i : ℕ) : ℝ := ∫ x,tailWeight g E i x * m x ∂dV g

theorem tail_mass_zero {m : X → ℝ} (hm : Integrable m (dV g)) (hn : ∀ x,0 ≤ m x) :
    Tendsto (tailMass g E m) atTop (𝓝 0) :=
  window_tendsto (tail_bound g E) (Eventually.of_forall (tail_zero g E)) hm hn

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
