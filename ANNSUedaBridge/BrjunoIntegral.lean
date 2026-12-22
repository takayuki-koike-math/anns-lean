module

public import ANNSUedaBridge.BrjunoDenominators

/-! # ANNS III.3.12. The two entries of a convergent are integers. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Brjuno
open GenContFract Schroeder SmallCycles
variable {θ : ℝ} {k n m i j N : ℕ}

theorem integral_aux (h : Irrational θ) (n : ℕ) :
    ∃ p q : ℤ, (GenContFract.of θ).contsAux n = ⟨p,q⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1,0,by simp⟩
  | one => exact ⟨⌊θ⌋,1,by simp⟩
  | more n i j =>
    obtain ⟨p,q,hpq⟩ := i
    obtain ⟨a,b,hab⟩ := j
    obtain ⟨gp,t⟩ : ∃ gp, (GenContFract.of θ).s.get? n = some gp :=
      Option.ne_none_iff_exists'.mp (infinite h n)
    obtain ⟨v,z,w⟩ := of_partNum_eq_one_and_exists_int_partDen_eq t
    refine ⟨z*a+p,z*b+q,?_⟩
    rw [contsAux_recurrence t hpq hab]
    simp [v,w]

theorem integral (h : Irrational θ) (n : ℕ) :
    ∃ p q : ℤ, (GenContFract.of θ).nums n = p ∧ denoms θ n = q := by
  obtain ⟨p,q,t⟩ := integral_aux h (n+1)
  refine ⟨p,q,?_⟩
  change ((GenContFract.of θ).contsAux (n+1)).a = p ∧
    ((GenContFract.of θ).contsAux (n+1)).b = q
  rw [t]
  exact ⟨rfl,rfl⟩

end Brjuno
end
end ANNS.ChapterIII.Dynamics
