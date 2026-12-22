module

public import ANNS.ChapterIII.RestrictCoefficientCurrent
public import ANNS.ChapterIII.PluriharmonicSmooth

/-! # ANNS III.2.100. Changes of potential at points of an arbitrary complex atlas, including poles -/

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
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

def Diff (A : Atlas X) (x : X) (u v : X → WithBot ℝ) (r : X → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, A.PluriharmonicAt (fun z ↦ (r z : ℂ)) y ∧ u y = v y + (r y : WithBot ℝ)

def SameAt (A : Atlas X) (x : X) (u v : X → WithBot ℝ) : Prop := ∃ r, Diff A x u v r

theorem Diff.near (hr : Diff A x u v r) : ∀ᶠ y in 𝓝 x,Diff A y u v r :=
  eventually_eventually_nhds.mpr hr

theorem Diff.unique (hr : Diff A x u v r) (hs : Diff A x u v s)
    (hx : x ∈ closure {y | v y ≠ ⊥}) : r x = s x := by
  have hc : ContinuousAt r x :=
    Complex.continuous_re.continuousAt.comp hr.self_of_nhds.1.continuousAt
  have hd : ContinuousAt s x :=
    Complex.continuous_re.continuousAt.comp hs.self_of_nhds.1.continuousAt
  have hn := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply tendsto_nhds_unique (hc.continuousWithinAt (s := {y | v y ≠ ⊥}))
  refine Tendsto.congr' ?_ hd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hr,
    mem_nhdsWithin_of_mem_nhds hs] with y hy hu hv
  have he := hu.2.symm.trans hv.2
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hy
  rw [← ha,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_eq_coe] at he
  exact (add_left_cancel he).symm

theorem SameAt.finite_iff (he : SameAt A x u v) : u x ≠ ⊥ ↔ v x ≠ ⊥ := by
  obtain ⟨r,hr⟩ := he
  simp [hr.self_of_nhds.2]

theorem SameAt.refl (A : Atlas X) (x : X) (u : X → WithBot ℝ) : SameAt A x u u := by
  refine ⟨0,Eventually.of_forall fun y ↦ ⟨?_,by simp⟩⟩
  exact Good.pluri (A := A) (f := fun _ ↦ ((0:ℝ) : ℂ)) analyticAt_const

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
