module

public import ANNS.ChapterIII.CuspTotalTransform

/-! # ANNS III.2.73. The divisor pushforward of the strict cusp and of each exceptional curve in (169). -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

abbrev domain := pushDomain Node.A.manifold A₂.smooth modification A₀.small
abbrev push := pushforward Node.A.manifold A₂.smooth modification A₀.small

theorem strict_eq :
    strictDivisor Node.A.manifold A₂.smooth modification D₀ = single C₃ :=
  (strict_single _ _ _ A₀.small divisorC).trans (congrArg single strict_cusp)

theorem strict_admitted : single C₃ ∈ domain :=
  strict_eq ▸ strict_mem Node.A.manifold A₂.smooth modification A₀.small D₀

theorem push_cusp : push ⟨single C₃,strict_admitted⟩ = D₀ := by
  change readBack _ _ _ _ (single C₃) = _
  rw [← strict_eq,read_strict]

theorem support_over {P : Weil.Component A₂.up.object}
    (he : Exceptional π₃ {PlaneCusp.origin} P) :
    Weil.support (single P) ⊆ π₃.val.base ⁻¹' {PlaneCusp.origin} := by
  rw [single_support]
  exact he

theorem contracted_mem {P : Weil.Component A₂.up.object}
    (he : Exceptional π₃ {PlaneCusp.origin} P) : single P ∈ domain :=
  exceptional_mem _ _ _ _ (support_over he)

theorem push_contracted {P : Weil.Component A₂.up.object}
    (he : Exceptional π₃ {PlaneCusp.origin} P) :
    push ⟨single P,contracted_mem he⟩ = 0 :=
  read_exceptional _ _ _ _ (support_over he)

theorem push_exceptional :
    push ⟨single E₁,contracted_mem contracted₁⟩ = 0 ∧
    push ⟨single E₂,contracted_mem contracted₂⟩ = 0 ∧
    push ⟨single E₃,contracted_mem contracted₃⟩ = 0 :=
  ⟨push_contracted contracted₁,push_contracted contracted₂,push_contracted contracted₃⟩

theorem push_composite :
    push ⟨pull₃ D₀,total_mem Node.A.manifold A₂.smooth modification A₀.small D₀⟩ = D₀ :=
  push_total _ _ _ _ _

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
