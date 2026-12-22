module

public import ANNS.ChapterIII.UniformDirTest

/-! # ANNS III.2.176. The real Dirichlet space and its dense test subspace. -/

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

abbrev Hilbert (D : Surface A) := Lp ℂ 2 D.μ

def Test.field (hu : D.Test u) : D.Hilbert := hu.mem.toLp (D.grad u)

theorem Test.field_ae (hu : D.Test u) : ⇑hu.field =ᵐ[D.μ] D.grad u := hu.mem.coeFn_toLp

def tests (D : Surface A) : Submodule ℝ D.Hilbert where
  carrier := {Z | ∃ u : X → ℝ,D.Test u ∧ ⇑Z =ᵐ[D.μ] D.grad u}
  zero_mem' := by
    refine ⟨0,Test.zero D,?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 D.μ] with x h
    exact h.trans (D.grad_const 0 x).symm
  add_mem' := by
    rintro Y Z ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    refine ⟨u+v,hu.add hv,?_⟩
    filter_upwards [Lp.coeFn_add Y Z,he,hf] with x h hy hz
    rw [h,Pi.add_apply,hy,hz,grad_add (hu.smooth x) (hv.smooth x)]
  smul_mem' := by
    rintro r Y ⟨u,hu,he⟩
    refine ⟨r • u,hu.smul r,?_⟩
    filter_upwards [Lp.coeFn_smul r Y,he] with x h hy
    rw [h,Pi.smul_apply,hy,grad_smul (hu.smooth x)]

theorem Test.in_tests (hu : D.Test u) : hu.field ∈ D.tests := ⟨u,hu,hu.field_ae⟩

abbrev exactSpace (D : Surface A) := D.tests.topologicalClosure

theorem approximate {Z : D.Hilbert} (hz : Z ∈ D.exactSpace) :
    ∃ (u : ℕ → X → ℝ), (∀ n,D.Test (u n)) ∧
      ∃ Y : ℕ → D.Hilbert,(∀ n,⇑(Y n) =ᵐ[D.μ] D.grad (u n)) ∧ Tendsto Y atTop (𝓝 Z) := by
  obtain ⟨Y,hY,hy⟩ := mem_closure_iff_seq_limit.mp
    (show Z ∈ closure (D.tests : Set D.Hilbert) from hz)
  choose u hu he using show ∀ n, ∃ u : X → ℝ, D.Test u ∧ ⇑(Y n) =ᵐ[D.μ] D.grad u from hY
  exact ⟨u,hu,Y,he,hy⟩

end Surface

end ANNS.ChapterIII.Uniformization
