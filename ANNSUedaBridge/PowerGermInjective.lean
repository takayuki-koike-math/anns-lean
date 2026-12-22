module

public import ANNSUedaBridge.RadialRestrictionValue

/-! # ANNS IV.1.44. Naturality and uniqueness of Taylor coefficients on the disc system. -/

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

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

variable (r : Radial A) (q : Radial D)

theorem coeff_restrict (d : D ≤ A) (n : ℕ) (f : Space A) :
    coeff q n (Kazama.restrict d f) = coeff r n f := by
  rw [coeff_apply,coeff_apply]
  have t := r.series (analytic f) (show Radius A (baseRadius D) from ⟨q.base.1,d q.base.2⟩)
  refine congrFun ((q.series (analytic (Kazama.restrict d f)) q.base).unique
    (t.congr ?_) q.base.1) _
  intro z hz
  rw [extend_eq _ (q.circle q.base hz),extend_eq _ (d (q.circle q.base hz))]
  exact (cut_eval d f ⟨z,q.circle q.base hz⟩).symm

include r in
theorem determined (h0 : (0:ℂ) ∈ A) {f g : Space A}
    (h : ∀ n,coeff r n f = coeff r n g) : f = g := by
  have e : expand A (extend (values A f)) = expand A (extend (values A g)) := by
    funext k
    by_cases l : k < 0
    · rw [r.negative (analytic f) h0 l,r.negative (analytic g) h0 l]
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt l)
    rw [← coeff_apply r n,← coeff_apply r n,h]
  apply values_ext
  intro z
  have a := r.ext (analytic f) (analytic g) e z.property
  rw [extend_eq _ z.property,extend_eq _ z.property] at a
  exact a

theorem move_injective (i j : ℕ) (l : i ≤ j) :
    Injective ((discs hm).move i j l) := by
  intro f g e
  apply determined (isRadial hm i) (nonempty hm i)
  intro n
  rw [← coeff_restrict (isRadial hm i) (isRadial hm j) (decreasing hm l),
      ← coeff_restrict (isRadial hm i) (isRadial hm j) (decreasing hm l) n g]
  exact congrArg (coeff (isRadial hm j) n) e

theorem ofDisc_injective (i : ℕ) : Injective (ofDisc hm i) :=
  (discs hm).leg_injective (move_injective hm) i

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
