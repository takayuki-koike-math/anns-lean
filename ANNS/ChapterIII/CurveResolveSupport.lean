module

public import ANNS.ChapterIII.CurveResolveStalk
public import ANNS.ChapterIII.CrossingDivisor
public import ANNS.ChapterIII.ResolutionIdentity

/-! # ANNS III.2.71–72. Each effective divisor of a smooth curve has simple normal crossings. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}


set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Dimension
open scoped ENat
namespace Curve

variable (h : IsComplexManifold R) (b : PureDim R 1)

open Crossings

include h b in
theorem near_point (L : Weil.Divisor R) (x : R.space) :
    ∀ᶠ y in 𝓝 x, y ∈ Weil.support L → y = x := by
  filter_upwards [Weil.near L x] with y hy
  rintro ⟨P,hp,hq⟩
  have hx := hy (show P ∈ Weil.through L y from ⟨hp,hq⟩)
  exact (CurveIndex.singleton h b x P hx.2).le hq

include h b in
theorem normal (L : Weil.Divisor R) (hx : x ∈ Weil.support L) :
    NormalAt R (Weil.support L) x := by
  obtain ⟨a,ha⟩ := (b x).patch
  let j : Fin a.dim := ⟨0,by omega⟩
  refine ⟨a,{j},Finset.singleton_nonempty _,?_⟩
  have ht : Tendsto a.i.val.base (𝓝 a.center) (𝓝 x) := by
    rw [← (congrArg (fun p : R.space => 𝓝 p) a.atCenter)]
    exact a.i.val.base.hom.continuous.tendsto _
  filter_upwards [ht.eventually (near_point h b L x)] with q hq
  constructor
  · intro hm
    have he : q = a.center := a.immersion.base_open.injective ((hq hm).trans a.atCenter.symm)
    exact ⟨j,Finset.mem_singleton_self _,by rw [he]⟩
  rintro ⟨k,_,hk⟩
  have he : q = a.center := by
    apply Subtype.ext
    funext i
    have : i = k := Fin.ext (by omega)
    exact this.symm ▸ hk
  rwa [he,a.atCenter]

include h b in
theorem snc {L : Weil.Divisor R} (he : Weil.Effective L) : HasSNC L := by
  apply (snc_iff h he).mpr
  refine ⟨fun _ => normal h b L,?_⟩
  intro P _ x hx
  rw [CurveIndex.singleton h b x P hx]
  exact (point_smooth (example_2_31_i h) x).2 x rfl

include h b in
theorem resolve (hi : I.IsCoherent) (hn : NonzeroOnComponents I) :
    LogResolution I (𝟙 R) := by
  obtain ⟨D,hD,rfl⟩ := (invertible_iff_cartier.mp (invertible h b hi hn)).exists
  exact resolves_snc h hD (snc h b ((effective_compare h D).mp hD))

end Curve

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
