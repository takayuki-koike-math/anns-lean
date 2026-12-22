module

public import ANNSUedaBridge.JetReducedLift

/-! # ANNS IV.6.7. Frames inducing any prescribed trivialization on the center. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line
open GlobalJet
variable {m n k : ℕ} {J : Type} {U : J → Set X} {P : Line U}

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hk : IsCompact C)
  (hc : C ⊆ ⋃ i,U i)

include hr hk hc

theorem prescribed_frame (h : P.JetTrivial C n) (s : P.JetSection C 0)
    (hs : s.Generates) :
    ∃ t : P.JetSection C n, t.Generates ∧ t.cut (Nat.zero_le n) = s := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu,e⟩ := (t.cut (Nat.zero_le n)).transitive hc
    (t.cut_generates _ ht) s hs
  refine ⟨t.twist (GlobalJet.lift hr hk n u),t.twist_generates ht (lift_unit hr hk n hu),?_⟩
  rw [JetSection.cut_twist,GlobalJet.down_zero,e]

theorem compatible_prescribed (h : P.formalClass hc = 1) (s : P.JetSection C 0)
    (hs : s.Generates) :
    ∃ t : P.CompatibleSections C, t.jet 0 = s ∧ ∀ n,(t.jet n).Generates := by
  obtain ⟨a⟩ := (P.formal_iff hc).mp h
  obtain ⟨u,hu,he⟩ := (a.sections.jet 0).transitive hc (a.generates 0) s hs
  let t (n : ℕ) := (a.sections.jet n).twist (GlobalJet.lift hr hk n u)
  have ee (m n : ℕ) (hm : m ≤ n) : (t n).cut hm = t m := by
    have e : (a.sections.jet n).cut hm = a.sections.jet m :=
      JetSection.ext (a.sections.compat m n hm)
    unfold t
    rw [JetSection.cut_twist,e,down_lift]
  have hu0 : GlobalJet.lift hr hk 0 u = u :=
    (truncate_refl C 0 ⊤ _).symm.trans (GlobalJet.down_zero hr hk 0 u)
  refine ⟨⟨t,fun m n hm i => congrArg (fun x => x.part i) (ee m n hm)⟩,?_,
    fun n => JetSection.twist_generates _ (a.generates n) (lift_unit hr hk n hu)⟩
  change (a.sections.jet 0).twist (GlobalJet.lift hr hk 0 u) = s
  rw [hu0,he]

end Line

end
end ANNS.ChapterIV.SmoothCurve
