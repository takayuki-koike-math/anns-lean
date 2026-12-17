module

public import ANNS.ChapterIII.MatrixInertia
public import ANNS.ChapterIII.FormPullback
public import ANNS.ChapterIII.BiholomorphicDifferential
public import ANNS.ChapterIII.LeviComposition

/-! # ANNS III.1, pp.374–375. Formula (126) and the invariants in (126) and (127) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

open Hypersurface Jacobian

variable {F G : H n → H n} {U V : Set (H n)}

/-- Inertia is ordered as positive, negative, zero. No assertion about individual eigenvalues. -/
structure SameInvariants (B A : Mat n) : Prop where
  hermitian : B.IsHermitian
  rank_eq : B.rank = A.rank
  inertia_eq : inertia B = inertia A
  posDef_iff : B.PosDef ↔ A.PosDef
  posSemidef_iff : B.PosSemidef ↔ A.PosSemidef
  zero_iff : B = 0 ↔ A = 0

theorem same_of_invertible {A P : Mat n} (ha : A.IsHermitian) (hp : P.det ≠ 0) :
    SameInvariants (pull A P) A :=
  ⟨Sylvester.hermitian_pull ha P,Sylvester.rank_pull _ hp,Sylvester.inertia_pull ha hp,
    Sylvester.posDef_pull _ hp,Sylvester.posSemidef_pull _ hp,Sylvester.zero_pull _ hp⟩

theorem formula_126 (a : H n → Mat n) (F : H n → H n) (x : H n) :
    pullMetric a F x = (hol F x)ᵀ * a (F x) * (hol F x).map star :=
  pull_eq _ _

theorem metric_invariants (ha : (a (F x)).IsHermitian) (h : Biholomorphic F G U V) (hx : x ∈ U) :
    SameInvariants (pullMetric a F x) (a (F x)) :=
  same_of_invertible ha (h.det_ne hx)

open Levi Defining in
theorem hessian_invariants {ρ : H n → ℝ} (hr : ContDiffAt ℝ 2 ρ (F x))
    (h : Biholomorphic F G U V) (hx : x ∈ U) :
    SameInvariants (hessian (lift (ρ ∘ F)) x) (hessian (lift ρ) (F x)) := by
  change SameInvariants (hessian (lift ρ ∘ F) x) _
  rw [formula_127 (smooth_lift hr) (h.forward x hx)]
  exact same_of_invertible (hessian_real (smooth_lift hr)
    (Eventually.of_forall (lift_real ρ))) (h.det_ne hx)

end ANNS.ChapterIII.NormalCoordinates
