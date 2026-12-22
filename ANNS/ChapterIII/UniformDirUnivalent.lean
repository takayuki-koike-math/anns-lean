module

public import ANNS.ChapterIII.UniformDirCompare

/-! # ANNS III.2.176. A dipole with zero Dirichlet boundary data is univalent. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]


namespace Dipole

variable (P : Dipole D p)

variable [T2Space X] [ConnectedSpace X]

/-- The two interior sheets would contribute twice the same positive mass, whereas
the punctured cap subtracts it just once. The remaining negative contribution is
bounded by the Dirichlet error, which can be made strictly smaller than that mass. -/
theorem univalent : InjOn P.map {p}ᶜ := by
  by_contra he
  obtain ⟨S,T,K,z,r,hr,hd,hc,hk,hp,hs,ht⟩ := P.pole.twins D.b he
  let Q : Planar.Probe := ⟨z,r,hr⟩
  obtain ⟨E,hE,hR⟩ := P.pole.exterior D.b hk hp (‖z‖ + r)
  obtain ⟨v,a,hv,hε,ha⟩ := P.relative (hk.union E.compact) Q.positive
  let H : Fitting P E := ⟨v,a,hv,fun x h => ha x (.inr h)⟩
  have hj : S.s ∪ T.s ⊆ K := union_subset hs ht
  exact hε.not_ge (H.lower_energy Q S T hd (hE.mono E.subset hj) hR
    (fun x h => ha x (.inl (hj h))) hc)

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
