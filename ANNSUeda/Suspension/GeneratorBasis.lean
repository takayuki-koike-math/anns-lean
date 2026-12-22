module

public import ANNSUeda.Suspension.PeriodWinding

/-! # ANNS IV.7. The oriented generators of the fundamental group and their holonomy. -/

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

open ANNS.AlgebraicTopology

def periodsHom : (ℤ × ℤ) →+ S.base.ker where
  toFun x := ⟨(x.1:ℂ) + x.2 * S.τ,S.period x.1 x.2⟩
  map_zero' := by ext; simp
  map_add' p q := by
    apply Subtype.ext
    change (((p.1+q.1:ℤ):ℂ) + ((p.2+q.2:ℤ):ℂ) * S.τ) =
      (p.1 + p.2 * S.τ) + (q.1 + q.2 * S.τ)
    push_cast
    ring

theorem periods_bijective : Bijective S.periodsHom := by
  constructor
  · rintro ⟨m,n⟩ ⟨k,l⟩ h
    have e : (m:ℂ) + n * S.τ = k + l * S.τ := congrArg Subtype.val h
    have e' := congrArg Complex.im e
    simp at e'
    have en : n = l := e'.resolve_right S.upper.ne'
    subst l
    have em : m = k := by exact_mod_cast add_right_cancel e
    rw [em]
  · rintro ⟨z,hz⟩
    obtain ⟨m,n,rfl⟩ := S.period_iff.mp hz
    exact ⟨(m,n),rfl⟩

/-- The marking by the two oriented loops identifies the traversal-order
fundamental group of the elliptic base with the full integral lattice. -/
def marking : Pi1 Torus 0 ≃* Multiplicative (ℤ × ℤ) :=
  S.winding.trans (AddEquiv.ofBijective S.periodsHom S.periods_bijective).symm.toMultiplicative

theorem marking_period (m n : ℤ) :
    S.marking (loopClass (S.marked _ (S.period m n))) = .ofAdd (m,n) := by
  change Multiplicative.ofAdd ((AddEquiv.ofBijective S.periodsHom
    S.periods_bijective).symm (S.winding _).toAdd) = _
  rw [S.winding_marked]
  exact congrArg Multiplicative.ofAdd ((AddEquiv.ofBijective S.periodsHom
    S.periods_bijective).symm_apply_apply (m,n))

theorem marking_first : S.marking (loopClass S.first) = .ofAdd (1,0) := by
  simpa [first] using S.marking_period 1 0

theorem marking_second : S.marking (loopClass S.second) = .ofAdd (0,1) := by
  simpa [second] using S.marking_period 0 1

theorem holonomy_generators :
    S.marking (loopClass S.first) = .ofAdd (1,0) ∧
    S.marking (loopClass S.second) = .ofAdd (0,1) ∧
    S.Holonomy S.first id ∧ S.Holonomy S.second S.f :=
  ⟨S.marking_first,S.marking_second,S.holonomy_first,S.holonomy_second⟩

end Data

end
end ANNS.ChapterIV.Suspension
