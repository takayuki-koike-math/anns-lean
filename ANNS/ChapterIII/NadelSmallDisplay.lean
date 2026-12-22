module

public import ANNS.ChapterIII.NadelSmall

/-! # ANNS III.2.135. Local primitives with their weighted coefficients -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral



variable {Ω Δ : Opens (H m)} {u v : H m → ℝ} {T : DistributionColumn Ω 1}


theorem Solvable.degree (h : Solvable Ω u) (he : m = p)
    (ht : ∀ i,T i ∈ forms (Current Ω) m p (q+1))
    (hf : Fits Ω u p (q+1) T) (hz : dbarColumn T = 0) :
    ∃ v : DistributionColumn Ω 1, (∀ i,v i ∈ forms (Current Ω) m p q) ∧
      Fits Ω u p q v ∧ dbarColumn v = T := by
  subst p
  exact h q T ht hf hz

theorem local_display (d : P.Display) (hx : x ∈ d.base) (hs : s.Semipositive)
    (he : d.dim = p) {t : P.CurrentForm U p (q+1)} (i : d.base ≤ U)
    (hf : Framed s d p (q+1) (t.val ⟨d,i⟩)) (hz : P.currentDbar U p (q+1) t = 0) :
    ∃ (e : P.Display) (_ : x ∈ e.base) (j : e.base ≤ U) (v : P.CurrentForm e.base p q),
      Framed s e p q (v.val ⟨e,le_rfl⟩) ∧ P.currentDbar e.base p q v = P.restrictCurrent p (q+1) j t := by
  obtain ⟨Δ,hΔ,iΔ,hS⟩ := small_solvable (s.local_L1 d) (hs d) (d.to_domain hx)
  obtain ⟨W,hW,rfl⟩ := d.cut_domain_exists iΔ hx hΔ
  let e := d.cut W
  have j := (d.cut_le W).trans i
  have ht : Fits e.domain (s.weight d ∘ d.e.symm) p (q+1) (t.val ⟨e,j⟩) := by
    rw [t.change e d j i (d.cut_le W),show e.transformCurrent d (d.cut_le W) (t.val ⟨d,i⟩) =
      (fun l => PotentialCurrent.restrict (d.cut_domain_le W) (t.val ⟨d,i⟩ l)) from
        funext (d.transformCurrent_cut W _)]
    exact (fits_chart.mp hf).mono _
  have hZ : dbarColumn (t.val ⟨e,j⟩) = 0 := by
    change (P.currentDbar U p (q+1) t).val ⟨e,j⟩ = _
    rw [hz]
    rfl
  obtain ⟨u,hu,hw,hD⟩ := hS.degree he (t.degree e j) ht hZ
  refine ⟨e,hW,j,e.assembleCurrent u hu,?_,e.current_ext ?_⟩
  · rw [e.assembleCurrent_column]
    exact fits_chart.mpr hw
  change dbarColumn ((e.assembleCurrent u hu).val ⟨e,le_rfl⟩) = t.val ⟨e,j⟩
  rw [e.assembleCurrent_column,hD]


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
