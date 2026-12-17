module

public import ANNS.ChapterIII.BlowdownProper

/-! # ANNS III.2.15. Holomorphic projectivization and the local inverse off the center. -/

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

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

variable (b : E ≃L[ℂ] H (n+1))

variable {A : Atlas X} {x : X} {u : X → E} {F : X → ℙ ℂ E}

theorem mk_regular (hu : A.Good u x) (hn : u x ≠ 0)
    (hv : ∀ᶠ y in 𝓝 x, u y ∈ (F y).submodule) :
    A.RegularAt (atlas b) F x := by
  obtain ⟨e,he⟩ := (coordinates b).cover (F x)
  have h0 : lead e (u x) ≠ 0 := (mem_chartDomain_mk _ _ _).mp
    ((line_eq hn hv.self_of_nhds).symm ▸ he)
  have hL := hu.postcomp ((lead e).analyticAt _)
  have hI := hL.postcomp (analyticAt_id.inv h0)
  have hc : A.Good (fun z ↦ (lead e (u z))⁻¹ • rest e (u z)) x :=
    hI.smul (hu.postcomp ((rest e).analyticAt _))
  have hg : ∀ᶠ y in 𝓝 x, F y ∈ window e ∧
      (lead e (u y))⁻¹ • rest e (u y) = ratios e (F y) := by
    filter_upwards [hv,hL.continuousAt.eventually_ne h0,hu.continuousAt.eventually_ne hn]
      with y hy h v
    rw [← line_eq v hy]
    exact ⟨(mem_chartDomain_mk _ _ _).mpr h,(ratios_mk _ _).symm⟩
  have hr : A.Good (ratios e ∘ F) x := hc.congr (hg.mono fun _ h ↦ h.2)
  refine (regularAt_iff (admissible b e) he).mpr ⟨?_,good_pi.mp hr⟩
  exact ((continuous_point e).continuousAt.comp hr.continuousAt).congr_of_eventuallyEq
    (hg.mono fun y hy ↦ (point_ratios e hy.1).symm)

theorem lift_regular {f : X → Total b} (hu : A.Good u x) (hn : u x ≠ 0)
    (hv : ∀ᶠ y in 𝓝 x, beta b (f y) = u y) :
    A.RegularAt (structureAtlas b) f x := by
  refine (regular_iff b).mpr ⟨mk_regular b hu hn ?_,hu.congr (hv.mono fun _ h ↦ h.symm)⟩
  filter_upwards [hv] with y hy
  exact hy ▸ incident b (f y)

end Tautological

end ANNS.ChapterIII.ComplexGeometry
