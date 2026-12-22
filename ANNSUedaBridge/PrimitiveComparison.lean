module

public import ANNSUedaBridge.PrimitiveSharp

/-! # ANNS IV.3.5–9. Changing norms before taking the two extrema in (289) -/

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
namespace Best
variable {A : Type*} {G : Type*}
namespace Problem
variable (P : Problem A G) {g : G} {a : A} {K : ℝ}
variable {Q : Problem A G} {R : ℝ}

theorem price_all (h : P.FiniteCost) (hg : g ∈ P.exactSet) :
    P.price g ≤ P.C * P.target g := by
  rcases (P.target_nonneg g hg).eq_or_lt with t|t
  · obtain ⟨k,_,u⟩ := h
    obtain ⟨a,ha,m⟩ := u g hg
    refine (P.price_le ha).trans ?_
    simpa only [← t,mul_zero] using m
  exact P.price_bound h hg t

/-- The two factors may be used in opposite directions. They compare
the original norms, not the primitive infima or their suprema. -/
structure Comparison (Q : Problem A G) (R : ℝ) : Prop where
  one : 1 ≤ R
  valid : Q.exactSet ⊆ P.exactSet
  right : ∀ g ∈ Q.exactSet, P.target g ≤ R * Q.target g
  left : ∀ g ∈ Q.exactSet, ∀ a,P.primitive g a →
    Q.primitive g a ∧ Q.source a ≤ R * P.source a

namespace Comparison
variable {P} (d : P.Comparison Q R)
include d

theorem pos : 0 < R := zero_lt_one.trans_le d.one

theorem scale (h : P.Bound K) (hk : 0 ≤ K) : Q.Bound (R^2 * K) := by
  intro g hg
  obtain ⟨a,ha,t⟩ := h g (d.valid hg)
  obtain ⟨u,v⟩ := d.left g hg a ha
  refine ⟨a,u,v.trans ?_⟩
  have b := t.trans (mul_le_mul_of_nonneg_left (d.right g hg) hk)
  exact (mul_le_mul_of_nonneg_left b d.pos.le).trans_eq (by ring)

theorem finite (h : P.FiniteCost) : Q.FiniteCost := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨_,mul_pos (pow_pos d.pos 2) t,d.scale e t.le⟩

theorem price_le (h : P.FiniteCost) (hg : g ∈ Q.exactSet) :
    Q.price g ≤ R * P.price g := by
  apply (div_le_iff₀' d.pos).mp
  apply le_csInf (P.nonempty_costs h (d.valid hg))
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨u,v⟩ := d.left g hg a ha
  exact (div_le_iff₀' d.pos).mpr ((Q.price_le u).trans v)

/-- Sharp comparison.  In particular no extraneous factor 2 accumulates
under repeated metric changes. -/
theorem constant_le (h : P.FiniteCost) : Q.C ≤ R^2 * P.C := by
  refine max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ d.one) P.one_le) ?_
  apply csSup_le ⟨0,Q.zero_ratio⟩
  rintro _ (rfl|⟨g,hg,e,rfl⟩)
  · exact mul_nonneg (sq_nonneg _) P.pos.le
  apply (div_le_iff₀ e).mpr
  have v := (P.price_all h (d.valid hg)).trans
    (mul_le_mul_of_nonneg_left (d.right g hg) P.pos.le)
  exact (d.price_le h hg).trans ((mul_le_mul_of_nonneg_left v d.pos.le).trans_eq (by ring))

end Comparison
end Problem
end Best
end
end ANNS.ChapterIV.JetTopology
