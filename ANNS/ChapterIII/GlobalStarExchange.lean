module

public import ANNS.ChapterIII.GlobalKahlerBrackets
public import ANNS.ChapterIII.KahlerDuality

/-! # ANNS III.2.106. Duality for the full mixed operators on arbitrary open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open NormalCoordinates

set_option maxRecDepth 4096

local notation "S₁" => starE g P U

theorem star_up (v : P.MixedForm U) : S₁ (wedgeE g P U v) = lowerE g P U (S₁ v) := by
  apply Subtype.ext
  funext a i
  apply Bidegree.evaluate_ext
  intro z hz
  let G := a.val.baseMetric g
  change Bidegree.evaluate a.val.domain z (Natural.star.localOp G
    (Natural.up.localOp G (v.val a i))) =
    Bidegree.evaluate a.val.domain z (Natural.down.localOp G
      (Natural.star.localOp G (v.val a i)))
  simp only [Natural.local_apply _ _ _ hz]
  exact metric_star_up (G.pos z hz) (Bidegree.evaluate a.val.domain z (v.val a i))

theorem star_down (v : P.MixedForm U) : S₁ (lowerE g P U v) = wedgeE g P U (S₁ v) := by
  rw [lambda_eq,← wedge_eq]
  exact inverse_right g (wedgeE g P U (starE g P U v))

theorem hol_odd (v : P.MixedForm U) :
    S₁ (S₁ (hol h U (S₁ (S₁ v)))) = -hol h U v := by
  apply Subtype.ext
  funext a
  let G := a.val.baseMetric g
  change signC G r (holOp (h.Γ a.val) (signC G r (v.val a))) =
    -holOp (h.Γ a.val) (v.val a)
  rw [hol_sign G (h.gamma_type _),map_neg,sign_twice]

theorem anti_odd (v : P.MixedForm U) :
    S₁ (S₁ (anti P U (S₁ (S₁ v)))) = -anti P U v := by
  apply Subtype.ext
  funext a
  let G := a.val.baseMetric g
  let D := WithFrame.component a.val.domain r .anti
  change signC G r (D (signC G r (v.val a))) = -D (v.val a)
  unfold D
  rw [anti_sign,map_neg,sign_twice]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
