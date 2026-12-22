module

public import ANNSUedaBridge.AdicPlaneCenter

/-! # ANNS IV.2.20. Local holomorphic representatives for each coefficient of a section of the completed sheaf -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

variable {A B : Opens ℂ}


def readings (s : Sec A) (n : ℕ) (u : A) : HolGerm ℂ :=
  PowerSeries.coeff n (expand u (atJet s u))

theorem local_read (s : Sec A) (n : ℕ) (x : A) :
    ∃ g : ℂ → ℂ, ∀ᶠ t in 𝓝 x.val, ∃ a : AnalyticAt ℂ g t,
      ∀ h : t ∈ A, readings s n ⟨t,h⟩ = Oka.germAt g t a := by
  obtain ⟨D,r,b,m⟩ := s.property (inc x) n
  let r' : atlas.Ring D := r
  refine ⟨coefficient (Atlas.extend r') n,?_⟩
  have pm : ∀ᶠ t in 𝓝 x.val, point t ∈ D :=
    (show Continuous point from continuous_id.prodMk continuous_const).continuousAt
      |>.eventually (D.isOpen.mem_nhds b)
  filter_upwards [identify.continuous.continuousAt (x:=x.val) |>.eventually m,pm] with t mt bt
  refine ⟨coeff_regular (regular r' bt) n,?_⟩
  intro h
  have v : level _ n (atJet s ⟨t,h⟩) = level _ n (Tower.of _ (germAt R bt r')) := mt h bt
  apply ((finite_iff t n _ _).mp v n le_rfl).trans
  rw [expand_analytic bt r',coeff_at]

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
