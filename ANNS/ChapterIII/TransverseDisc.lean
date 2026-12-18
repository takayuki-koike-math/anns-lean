module

public import ANNS.ChapterIII.GenericOrder
public import Oka.FiniteAlgebra

/-! # ANNS III.2.62. Existence of transverse discs in every chart and the one-variable order -/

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

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

open scoped Weierstrass
open Oka (HolGerm)
open Oka.HolGerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def disc (e : LocalRing R x ≃+* HolGerm E) (v : E) :
    LocalRing R x →+* HolGerm ℂ :=
  (Oka.Third.baseChange (ray v) (ray_zero v) (ray_analytic v)).comp e.toRingHom

theorem disc_point (e : LocalRing R x ≃+* HolGerm E) (v : E) (a : LocalRing R x) :
    pointOrder (disc e v a) = radial (e a) v := by
  change pointOrder (Oka.germAt _ _ (analytic_radial (e a) v)) = _
  rw [Oka.germAt_zero_center,one_variable]
  rfl

theorem exists_transverse [FiniteDimensional ℂ E] (ha : Hypersurface R A)
    (hr : x ∈ Reduction.regularPart R A) {a : LocalRing R x}
    (ht : (vanishing R A).atPoint x = Ideal.span {a}) (e : LocalRing R x ≃+* HolGerm E) :
    ∃ v : E, pointOrder (disc e v a) = 1 := by
  have he : pointOrder (e a) = ↑(1 : ℕ) := by
    rw [pointOrder_equiv,smooth_order ha hr ht,Nat.cast_one]
  obtain ⟨v,hv,_⟩ := common_line he he
  exact ⟨v,(disc_point e v a).trans (hv.trans Nat.cast_one)⟩

theorem transverse_line (ha : Hypersurface R A) (he : exponent A F = k)
    (hx : x ∈ A \ exceptional A F k)
    {a : LocalRing R x} (ht : (vanishing R A).atPoint x = Ideal.span {a})
    (e : LocalRing R x ≃+* HolGerm E) (v : E) (hv : radial (e a) v = 1) :
    analyticOrderAt ((e (F.germ x)).representative ∘ ray v) 0 = exponent A F := by
  change radial (e (F.germ x)) v = _
  rw [← disc_point,disc_test (disc e v) (general_factor ha hx ht)
    ((disc_point e v a).trans hv),he]

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
