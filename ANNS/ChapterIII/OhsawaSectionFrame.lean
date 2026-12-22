module

public import ANNS.ChapterIII.OhsawaUniformApproximation
public import ANNS.ChapterIII.DivisorSectionEquation

/-! # ANNS III.2.194. A nonvanishing global section as a frame on its nonzero locus. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2570000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L
variable (σ : Global L) (h : L.data.Metric) (g : Fundamental.Metric b)
variable (hn : ∀ x ∈ U, ev L x σ ≠ 0)
open DivisorMetric

theorem section_span (hx : ev L x σ ≠ 0) (v : L.V x) :
    ∃ c : ℂ, v = c • ev L x σ := by
  obtain ⟨a,ha⟩ := L.data.displays_cover x
  have d : a.frame.read x (ev L x σ) 0 ≠ 0 :=
    mt (coeff_zero σ a ha).mp hx
  refine ⟨a.frame.read x v 0 / a.frame.read x (ev L x σ) 0, ?_⟩
  conv_rhs => arg 2; rw [Metric.frame_span a ha (ev L x σ)]
  rw [smul_smul,div_mul_cancel₀ _ d]
  exact Metric.frame_span a ha v

def sectionBasis (hx : ev L x σ ≠ 0) : Module.Basis (Fin 1) ℂ (L.V x) :=
  Module.Basis.mk (v:=fun _ => ev L x σ)
    (by
      apply Fintype.linearIndependent_iff.mpr
      intro f e i
      rw [Fin.sum_univ_one] at e
      rw [Subsingleton.elim i 0]
      exact (smul_eq_zero.mp e).resolve_right hx)
    (by
      intro v _
      obtain ⟨c,rfl⟩ := section_span σ hx v
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))

theorem sectionBasis_apply (hx : ev L x σ ≠ 0) (i : Fin 1) :
    sectionBasis σ hx i = ev L x σ := by
  rw [sectionBasis,Module.Basis.mk_apply]

def sectionFrame : L.data.Frame U where
  basis y := sectionBasis σ (hn y.val y.property)
  sections j := by
    have e : (fun y : U => sectionBasis σ (hn y.val y.property) j) =
        (L.data.resHol (show U ≤ ⊤ from le_top) σ).val :=
      funext fun y => sectionBasis_apply σ (hn y.val y.property) j
    rw [e]
    exact (L.data.resHol le_top σ).property

theorem section_write (hx : x ∈ U) :
    (sectionFrame σ hn).write x (Pi.single 0 1) = ev L x σ :=
  ((sectionFrame σ hn).column hx 0).trans (sectionBasis_apply σ (hn x hx) 0)

theorem section_read (hx : x ∈ U) : evalFrame L (sectionFrame σ hn) x σ = 1 := by
  change (sectionFrame σ hn).read x (ev L x σ) 0 = 1
  rw [← section_write σ hn hx,Frame.read_write _ hx,Pi.single_eq_same]

end ANNS.ChapterIII.Ohsawa

