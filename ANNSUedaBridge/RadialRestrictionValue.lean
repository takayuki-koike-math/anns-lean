module

public import ANNSUedaBridge.RestrictedAnalytic

/-! # ANNS IV.1.44. Continuous coefficient maps on positive discs via Cauchy's formula. -/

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

variable (r : Radial A) {R : ℝ}

/-- Restrict a holomorphic function to a fixed circle and multiply
by the Cauchy weight. -/
def weight (r : Radial A) (q : Radius A R) (n : ℤ) (f : Space A) :
    C(↥(Loop R),ℂ) :=
  monomial q.1 (-n-1) * (values A f).comp (inclusion q r)
where
  inclusion (q : Radius A R) (r : Radial A) : C(↥(Loop R),↥A) :=
    ⟨Set.inclusion (r.circle q),continuous_inclusion _⟩

theorem weight_continuous (q : Radius A R) (n : ℤ) :
    Continuous (weight r q n) :=
  continuous_const.mul ((ContinuousMap.continuous_precomp _).comp (values A).continuous)

def cauchy (r : Radial A) (q : Radius A R) (n : ℤ) : Space A →L[ℂ] ℂ where
  toFun f := integrate q.1 (weight r q n f)
  map_add' f g := by
    rw [← map_add]
    exact congrArg (integrate q.1) (ContinuousMap.ext fun x => mul_add _ _ _)
  map_smul' c f := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg (integrate q.1)
    exact ContinuousMap.ext fun x => mul_left_comm _ _ _
  cont := (integrate q.1).continuous.comp (weight_continuous r q n)

theorem cauchy_value (q : Radius A R) (n : ℤ) (f : Space A) :
    cauchy r q n f = expand A (extend (values A f)) n := by
  refine (integrate_eq (n:=n) q.1 (weight r q n f) (extend (values A f)) ?_).trans
    (r.extract (analytic f) q n)
  intro z hz
  rw [extend_eq _ (r.circle q hz)]
  rfl

def coeff (r : Radial A) (n : ℕ) : Space A →L[ℂ] ℂ := cauchy r r.base n

theorem coeff_apply (n : ℕ) (f : Space A) :
    coeff r n f = expand A (extend (values A f)) n := cauchy_value r r.base n f

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
