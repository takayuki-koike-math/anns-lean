module

public import ANNS.ChapterIII.DivisorIntegralAdd
public import ANNS.ChapterIII.DivisorCanonicalZeros

/-! # ANNS III.2.139–140. The positive and negative equation families and their integration currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open Cartier Cartier.Twist Principal
open AnalyticGeometry.Integration AnalyticGeometry.Integration.DivisorCurrent
open AnalyticGeometry.Integration.Source (Centers Test)
variable {R : LocRingSpC} (m : IsComplexManifold R) (D : Weil.Divisor R)


def part : Cartier.Divisor R := ofFamily (regular_of_ne m (product_ne m D))

theorem part_weil :
    toWeil m (part m D) = zeroDivisor m (product_ne m D) :=
  toWeil_family m _

theorem part_eff : Cartier.Effective (part m D) := by
  rw [effective_compare m,part_weil]
  exact Principal.effective _ _

theorem parts_weil : toWeil m (part m D) - toWeil m (part m (-D)) = D := by
  rw [part_weil,part_weil,recover_signed]

theorem parts : part m D / part m (-D) = ofWeil m D :=
  (toWeil_injective m) (by rw [toWeil_div,parts_weil,toWeil_ofWeil])

theorem part_zero (P : Weil.Component R) (hp : D.val P = 0) :
    (toWeil m (part m D)).val P = 0 := by
  rw [part_weil,recover,hp]
  rfl

variable {m D} {a : m.chart.atlas.Pure n} {C : Centers m a} {K : CompactExhaustion R.space}
    {T₀ : StrongDual ℂ (Test m a C K ((n-1)*2))}

theorem split_current (ht : IsDivisorIntegral m a C K D T₀) :
    ∃ Tpos Tneg, IsDivisorIntegral m a C K (toWeil m (part m D)) Tpos ∧
      IsDivisorIntegral m a C K (toWeil m (part m (-D))) Tneg ∧ T₀ = Tpos - Tneg := by
  obtain ⟨F,hF,rfl⟩ := ht
  have hp : Active (toWeil m (part m D)) F := fun P =>
    (hF P).imp_right fun h => ⟨part_zero _ _ P h.1,h.2⟩
  have hn : Active (toWeil m (part m (-D))) F := fun P =>
    (hF P).imp_right fun h => ⟨part_zero _ _ P (neg_eq_zero.mpr h.1),h.2⟩
  refine ⟨_,_,hp.isDivisorIntegral,hn.isDivisorIntegral,?_⟩
  exact (congrArg F.hom (parts_weil m D).symm).trans (map_sub F.hom _ _)

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
