module

public import Oka.GlobalZerosTail

/-! Free ideals with empty zero set on every noncompact holomorphically convex space, obtained by interpolation on the Remmert reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {T : Type} {E : Set X}

theorem separate_tail (h : Convexity.Interpolates A) [T1Space X]
    (d : IsClosed E) (l : _root_.IsDiscrete E) (p : X) :
    ∃ f : A.Global, A.val f p = 1 ∧ ∀ᶠ y : E in cofinite, A.val f y.val = 0 := by
  let K := {p} ∪ E
  have k : _root_.IsDiscrete K :=
    (finite_singleton p).isDiscrete.union l isClosed_singleton d
  obtain ⟨f,hf⟩ := h K (isClosed_singleton.union d) k (fun z => if z.val = p then 1 else 0)
  refine ⟨f,by simpa using hf ⟨p,Or.inl rfl⟩,?_⟩
  have e : ∀ᶠ y : E in cofinite, y.val ≠ p := by
    by_cases hp : p ∈ E
    · filter_upwards [eventually_cofinite_ne (⟨p,hp⟩ : E)] with y hy
      exact fun eq => hy (Subtype.ext eq)
    exact Eventually.of_forall fun y e => hp (e ▸ y.property)
  filter_upwards [e] with y ne
  simpa [ne] using hf ⟨y.val,Or.inr y.property⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (H : Convexity.Convex A) (a : Atlas A)
include H a

theorem free_ideal (k : ¬ CompactSpace X) :
    ∃ I : Ideal A.Global, I ≠ ⊤ ∧ ¬ I.FG ∧ locus I = ∅ := by
  obtain ⟨l,c,B,u,b,h,hf,_,_,_⟩ := Convexity.reduction H a
  have n : ¬ IsCompact (univ : Set (Convexity.Space A)) := by
    intro hk
    apply k
    exact ⟨by simpa using hf.isCompact_preimage hk⟩
  obtain ⟨F,_,d,g,hi⟩ := Leray.infinite_discrete isClosed_univ n
  have : Infinite F := infinite_coe_iff.mpr hi
  let r (z : F) := Convexity.select z.val
  have e : locus (tailIdeal A r) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨v,hv,w⟩ := separate_tail ((Convexity.interpolation_iff b).mp h) d g (Convexity.point A x)
    have hv' : pullRing u v ∈ tailIdeal A r := by
      change ∀ᶠ y : F in cofinite, A.val (pullRing u v) (Convexity.select y.val) = 0
      filter_upwards [w] with y hy
      rw [pull_value]
      change B.val v (Convexity.point A (Convexity.select y.val)) = 0
      rw [Convexity.point_select,hy]
    have eq := hx (pullRing u v) hv'
    rw [pull_value] at eq
    exact one_ne_zero (hv.symm.trans eq)
  refine ⟨_,tail_proper A r,fun hfg => ?_,e⟩
  obtain ⟨x,hx⟩ := tail_finite A r hfg
  rw [e] at hx
  exact hx
end Oka.Grauert.GlobalZeros
