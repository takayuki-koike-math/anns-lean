module

public import ANNSUedaBridge.WeightCycle

/-! # ANNS IV.3.3. Extracting a primitive from one finite jet. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
open Panels ANNS.ChapterII.OrderedCech Homogeneous
open scoped Panels Functions
namespace Dilation
variable (d : Dilation C) {J : Type} {Ω : Set X}
variable {D : Panels C} {A : Cover C J Ω} (S : D.Selection A)

theorem primitive (u : D.cycles) (b : S.Vertices) (a r : S.val)
    (c : space (S.window a ⊓ S.window r))
    (hc : ∀ y (ha : y ∈ S.window a) (hr : y ∈ S.window r),
      S.residual u b a r y = A.coord (S.chart a) y ^ (n+1) *
        ev (U := S.window a ⊓ S.window r) y ⟨ha,hr⟩ c)
    (ha : x ∈ d.tube (S.window a)) (hr : x ∈ d.tube (S.window r)) :
    d.weight n (lift (b a).val) x =
      d.weight n (lift (u.val (S.idx a) (S.idx r)).val) x + d.weight n (lift (b r).val) x := by
  have h₁ := d.center_mem ha
  have h₂ := d.center_mem hr
  have hm : d.act 0 x ∈ A.domain (S.chart a) := S.subset a h₁
  have hw := d.line (x := x) (t := 0)
    ((A.holomorphic (S.chart a)).contMDiffAt ((A.isOpen _).mem_nhds hm))
  have hf := d.line_regular (u.val (S.idx a) (S.idx r)) (x := x) (t := 0)
    ⟨S.le a h₁,S.le r h₂⟩
  apply coeff_primitive (d.line_regular (b a) h₁) hf (d.line_regular (b r) h₂) hw
    (d.line_regular c (x := x) (t := 0) ⟨h₁,h₂⟩) ((A.zero_iff _ _ hm).mpr (d.center x))
  have h := (d.time x).continuousAt (x := 0)
  filter_upwards [h ((S.window a).isOpen.mem_nhds h₁),h ((S.window r).isOpen.mem_nhds h₂)]
    with t h₃ h₄
  exact (hc _ h₃ h₄).trans
    (congrArg (A.coord (S.chart a) (d.act t x) ^ (n+1) * ·) (value c ⟨h₃,h₄⟩).symm)

end Dilation
end
end ANNS.ChapterIV.JetTopology
