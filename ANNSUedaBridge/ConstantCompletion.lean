module

public import ANNSUedaBridge.CoordinateTopology
public import ANNSUedaBridge.CoordinateRealization

/-! # ANNS IV.3.4. The constant tower with its projective topology -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem


variable {G : Type} [AddCommGroup G] [Module ℂ G] {W : ℕ → Type}
    [∀ n,AddCommGroup (W n)] [∀ n, Module ℂ (W n)]

namespace JetChart
variable (D : JetChart C G (fun _ => ℂ))
variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
    (h : ∀ n x,D.read n x = D.read 0 x)
include h

omit [T2Space X] in
theorem same (u : (completed C).HOne) (n : ℕ) :
    D.coordinate n u = D.coordinate 0 u := by
  obtain ⟨x,hx⟩ := D.represent n u
  rw [hx n le_rfl,hx 0 (Nat.zero_le n),h]

include hr hc in
theorem constant_bijective : Bijective (D.coordinate 0) := by
  refine ⟨?_,fun z => ?_⟩
  · intro u v e
    apply D.determined hr hc
    exact fun n => (D.same h u n).trans (e.trans (D.same h v n).symm)
  obtain ⟨x,rfl⟩ := D.full 0 z
  exact ⟨D.formal x,D.coordinate_formal _ _⟩

def constantIso (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
    (h : ∀ n x,D.read n x = D.read 0 x) :
    let _ := projectiveUniform hr hc
    (completed C).HOne ≃L[ℂ] ℂ := by
  let _ := projectiveUniform hr hc
  let f := LinearEquiv.ofBijective (D.coordinate 0) (D.constant_bijective hr hc h)
  refine { f with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact (D.continuous_iff hr hc id).mp continuous_id 0
  · apply (D.continuous_iff hr hc f.symm).mpr
    intro n
    refine continuous_id.congr fun z => ?_
    exact (f.apply_symm_apply z).symm.trans (D.same h (f.symm z) n).symm

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
