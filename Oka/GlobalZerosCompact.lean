module

public import Oka.GlobalZerosFree

/-! For a compact reduced complex space the finitely many points of the Remmert reduction suffice to generate any ideal from its zero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (H : Convexity.Convex A) (a : Atlas A)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem compact_convex [CompactSpace X] (A : Functions X) : Convexity.Convex A :=
  fun K _ => (A.hull_closed K).isCompact

include H a

theorem compact_principal [CompactSpace X] : Principal (unthick A) :=
  (cover_iff H a).mpr fun x => ⟨univ,isOpen_univ,isCompact_univ,mem_univ x⟩

theorem finite_reduction [CompactSpace X] : Finite (Convexity.Space A) := by
  have := (reduction_iff H a).mp (compact_principal H a)
  have c := isCompact_range (Convexity.quotient A).continuous
  rw [(Convexity.quotient A).surjective.range_eq] at c
  exact finite_univ_iff.mp (c.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x _ =>
    ⟨{x},isOpen_discrete _,by simp⟩))

theorem compact_ideal [CompactSpace X] (I : Ideal A.Global) :
    I.FG ∧ I = zeroIdeal (unthick A) (locus I) := by
  have := finite_reduction H a
  let _ := Fintype.ofFinite (Convexity.Space A)
  have t (p : Convexity.Space A) : ∃ v ∈ I, A.val v (Convexity.select p) = 0 →
      Convexity.select p ∈ locus I := by
    by_cases h : Convexity.select p ∈ locus I
    · exact ⟨0,I.zero_mem,fun _ => h⟩
    change ¬∀ v ∈ I, A.val v (Convexity.select p) = 0 at h
    push Not at h
    obtain ⟨v,hv,e⟩ := h
    exact ⟨v,hv,fun k => False.elim (e k)⟩
  choose s hs ht using t
  have l : ideal s ≤ I := Ideal.span_le.mpr (range_subset_iff.mpr hs)
  have e : I ≤ zeroIdeal (unthick A) (locus I) := fun v hv _ he => he v hv
  have d : zeroIdeal (unthick A) (locus I) ≤ ideal s := by
    rw [convex_ideal H a (compact_principal H a)]
    intro v hv x hx
    have eq := (Convexity.same A x _).mp (Convexity.point_select (Convexity.point A x)).symm
    have w := ht (Convexity.point A x)
      ((eq _).symm.trans (hx (Convexity.point A x)))
    exact (eq v).trans (hv _ w)
  have hi := le_antisymm l (e.trans d)
  exact ⟨hi ▸ Submodule.fg_span (finite_range s),le_antisymm e (d.trans l)⟩
end Oka.Grauert.GlobalZeros
