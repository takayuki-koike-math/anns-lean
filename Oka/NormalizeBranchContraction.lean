module

public import Oka.NormalizeBranchRegular
public import Oka.NormalizeMinimalEquiv
public import Oka.NormalizeNormalDomain
public import Oka.NormalizeFiniteStalk

/-! Normality is detected by divisibility by regular germs after passage to every branch. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X : Type} [TopologicalSpace X] {A : Functions X} {p : X}
variable [T2Space X] [LocallyCompactSpace X] (a : Atlas A)

include a

theorem branch_bijective (n : NormalAt A p) (w : Points A p) :
    Function.Bijective (branchMap w) := by
  have t := (single_iff_domain a).mpr (n.domain a)
  constructor
  · intro r s h
    exact branch_detects a fun v => by rw [t.elim v w]; exact h
  intro z
  obtain ⟨x,rfl⟩ := atBranch_onto a w z
  obtain ⟨r,rfl⟩ := (normalAt_iff_surjective a).mp n x
  exact ⟨r,(atBranch_scalar a w r).symm⟩

theorem normal_contract (n : NormalAt A p) (I : Ideal (baseStalk A p)) (b : baseStalk A p)
    (t : ∀ w : Points A p, branchMap w b ∈ I.map (branchMap w)) : b ∈ I := by
  let w : Points A p := ⟨lift a p,base_lift a p⟩
  have j := branch_bijective a n w
  obtain ⟨c,u,v⟩ := (Ideal.mem_map_iff_of_surjective _ j.2).mp (t w)
  exact j.1 v ▸ u

omit [LocallyCompactSpace X] in
theorem normal_of_divides
    (t : ∀ d ∈ nonZeroDivisors (baseStalk A p), ∀ b : baseStalk A p,
      (∀ w : Points A p, branchMap w d ∣ branchMap w b) → d ∣ b) :
    NormalAt A p := by
  apply (normalAt_iff_surjective a).mpr
  intro z
  obtain ⟨d,hd,k⟩ := stalk_denominator a p
  obtain ⟨b,hb⟩ := k z
  have q (w : Points A p) : branchMap w d ∣ branchMap w b := by
    have e := congrArg (atBranch a w) hb
    rw [map_mul,atBranch_scalar,atBranch_scalar] at e
    exact ⟨atBranch a w z,e.symm.trans (mul_comm _ _)⟩
  obtain ⟨c,e⟩ := t d hd b q
  refine ⟨c,sub_eq_zero.mp ?_⟩
  apply mem_nonZeroDivisors_iff_right.mp (scalar_regular a hd)
  rw [sub_mul,hb,e,map_mul,mul_comm,sub_self]

theorem normalAt_iff_divides :
    NormalAt A p ↔ ∀ d ∈ nonZeroDivisors (baseStalk A p), ∀ b : baseStalk A p,
      (∀ w : Points A p, branchMap w d ∣ branchMap w b) → d ∣ b := by
  refine ⟨fun n d _ b h => Ideal.mem_span_singleton.mp ?_,normal_of_divides a⟩
  apply normal_contract a n
  intro w
  rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  exact h w
end Oka.Grauert.Normalize
