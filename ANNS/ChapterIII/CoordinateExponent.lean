module

public import ANNS.ChapterIII.NormalMultiplicity
public import ANNS.ChapterIII.SectionExponent

/-! # ANNS III.2.62. The hypersurface exponent in any chart identifying the local ideal with a coordinate ideal -/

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

open Hardy
open Oka (HolGerm)
open Oka.HolGerm

variable {ι : Type} [Fintype ι] {j : ι}
    {P : FormalMultilinearSeries ℂ (Hardy.W ι) ℂ} {f : Hardy.W ι → ℂ}

theorem chart_order (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (F : Family R) (hx : x ∈ A) (e : LocalRing R x ≃+* HolGerm (Hardy.W ι))
    (ht : Ideal.map e.toRingHom ((vanishing R A).atPoint x) = Ideal.span {axis j}) :
    exponent A F = emultiplicity (axis j) (e (F.germ x)) := by
  rw [← stalk_order ha hi F hx,← order_equiv e,ht,order_principal]

theorem coordinate_formula (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (hx : x ∈ A) (e : LocalRing R x ≃+* HolGerm (Hardy.W ι))
    (ht : Ideal.map e.toRingHom ((vanishing R A).atPoint x) = Ideal.span {axis j})
    (hP : HasFPowerSeriesAt f P 0) (he : e (F.germ x) = ofFun f hP.analyticAt) :
    exponent A F = normalOrder j (coefficients P) := by
  rw [chart_order ha hi F hx e ht,he,normal_order j hP]

theorem coordinate_min (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (hx : x ∈ A) (e : LocalRing R x ≃+* HolGerm (Hardy.W ι))
    (ht : Ideal.map e.toRingHom ((vanishing R A).atPoint x) = Ideal.span {axis j})
    (hP : HasFPowerSeriesAt f P 0) (he : e (F.germ x) = ofFun f hP.analyticAt)
    (hn : F.germ x ≠ 0) :
    ∃ α : ι → ℕ, coefficients P α ≠ 0 ∧ exponent A F = (α j : ℕ∞) ∧
      ∀ β, coefficients P β ≠ 0 → α j ≤ β j := by
  obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp (mt (zero_germ_iff ha hi F hx).mpr hn)
  obtain ⟨α,hα,ha,hmin⟩ := normal_min ((coordinate_formula ha hi hx e ht hP he).symm.trans hr.symm)
  exact ⟨α,hα,ha.symm ▸ hr.symm,ha.symm ▸ hmin⟩

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
