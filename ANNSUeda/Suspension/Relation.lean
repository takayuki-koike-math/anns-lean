module

public import ANNSUeda.Suspension.Strip

/-! # ANNS IV.7. The gluing equivalence for (309), with no common invariant disc. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

/-- Equality of the projections, followed by one of the three possible
sheet displacements. If q is one strip above p, the lower coordinate of p
is the image of the upper coordinate of q under the return germ. -/
def Related (p q : ℂ × ℂ) : Prop :=
  S.base p.1 = S.base q.1 ∧
    ((p.1.im = q.1.im ∧ p.2 = q.2) ∨
     (q.1.im = p.1.im + S.τ.im ∧ p.2 = S.f q.2) ∨
     (p.1.im = q.1.im + S.τ.im ∧ q.2 = S.f p.2))

theorem related_refl (p : ℂ × ℂ) : S.Related p p := ⟨rfl,.inl ⟨rfl,rfl⟩⟩

theorem related_symm (h : S.Related p q) : S.Related q p := by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with ⟨e,d⟩ | h | h
  · exact .inl ⟨e.symm,d.symm⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem related_fiber (h : S.Related p q) (he : p.1 = q.1) : p = q := by
  refine Prod.ext he ?_
  rcases h.2 with h | h | h
  · exact h.2
  · linarith [h.1,congrArg Complex.im he,S.upper]
  · linarith [h.1,congrArg Complex.im he,S.upper]

theorem related_trans (hp : p ∈ S.window) (hr : r ∈ S.window)
    (h : S.Related p q) (k : S.Related q r) : S.Related p r := by
  refine ⟨h.1.trans k.1,?_⟩
  rcases h.2 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> rcases k.2 with ⟨c,d⟩ | ⟨c,d⟩ | ⟨c,d⟩
  · exact .inl ⟨a.trans c,b.trans d⟩
  · exact .inr (.inl ⟨by linarith,b.trans d⟩)
  · exact .inr (.inr ⟨by linarith,d.trans (congrArg S.f b.symm)⟩)
  · exact .inr (.inl ⟨by linarith,b.trans (congrArg S.f d)⟩)
  · exact (S.excludes hr.1 hp.1 (by linarith)).elim
  · exact .inl ⟨by linarith,b.trans d.symm⟩
  · exact .inr (.inr ⟨by linarith,d.symm.trans b⟩)
  · exact .inl ⟨by linarith,S.f.injOn hp.2 hr.2 (b.symm.trans d)⟩
  · exact (S.excludes hp.1 hr.1 (by linarith)).elim

def relation : Setoid S.window where
  r p q := S.Related p.val q.val
  iseqv := ⟨fun _ => S.related_refl _,fun h => S.related_symm h,
    fun {p _ r} h k => S.related_trans p.property r.property h k⟩

def Surface := Quotient S.relation

def proj : S.window → S.Surface := Quotient.mk S.relation

theorem proj_eq (p q : S.window) :
    S.proj p = S.proj q ↔ S.Related p.val q.val :=
  by
    change Quotient.mk S.relation p = Quotient.mk S.relation q ↔ _
    exact Quotient.eq

theorem onto : Surjective S.proj := Quotient.mk_surjective

end Data

end
end ANNS.ChapterIV.Suspension
