module

public import Oka.IdealSteinUnit

/-! On a Stein base locally generated systems of ideals are order isomorphic to saturated ideals of the global ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (hr : Coherent S (SheafOfModules.unit S))

include D H hr c

theorem Local.extend (h : Local P) : AnalyticSets.ext (sections P) = P := by
  have t := h.prescription c
  have j := Saturation.global_generators D c (idealSheaf c P) H (t.coherent c hr)
  funext y
  ext x
  rw [AnalyticSets.module_iff c,← values c,← j]
  change unitEquiv c y x ∈ stalkImage c (condition c (asPart c P)) y ↔ _
  rw [t.image c]
  exact mem_part c x

theorem Local.global (h : Local P) : Global P :=
  ⟨_,h.extend D c H hr⟩

theorem global_iff : Global P ↔ Local P :=
  ⟨fun h => h.local D c hr (Convexity.atlas_of_stein H),fun h => h.global D c H hr⟩

def correspondence :
    {K : Ideal (Coeff S ⊤) // AnalyticSets.sat K = K} ≃o {P : Ideals S // Local P} where
  toFun K := ⟨AnalyticSets.ext K.val,fromGlobal D c (Convexity.atlas_of_stein H) hr K.val⟩
  invFun P := ⟨sections P.val,by
    rw [← sections_ext D c (Convexity.atlas_of_stein H) hr,P.property.extend D c H hr]⟩
  left_inv K := Subtype.ext ((sections_ext D c (Convexity.atlas_of_stein H) hr K.val).trans K.property)
  right_inv P := Subtype.ext (P.property.extend D c H hr)
  map_rel_iff' := by
    intro I J
    change AnalyticSets.ext I.val ≤ AnalyticSets.ext J.val ↔ I.val ≤ J.val
    rw [adjoint,sections_ext D c (Convexity.atlas_of_stein H) hr,J.property]
end Oka.Grauert.IdealFamily
