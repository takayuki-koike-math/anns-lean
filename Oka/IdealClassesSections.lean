module

public import Oka.IdealSteinReduced
public import Oka.ClosedClassesExcision

/-! The kernel of a quotient on global sections is the saturation of the product by the global ideal, for an arbitrary choice of that ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (hr : Coherent S (SheafOfModules.unit S))

abbrev relations (M : SheafOfModules.{0} S) (K : Ideal (Coeff S ⊤)) :=
  Saturation.saturate (K • (⊤ : Submodule (Coeff S ⊤) (Sec M ⊤)))

variable (hM : Coherent S M) {v : M ⟶ N} {K : Ideal (Coeff S ⊤)}

include D H hM in
theorem Presents.kernel (h : Presents c (AnalyticSets.ext K) v) :
    LinearMap.ker (action v ⊤) = relations M K := by
  ext s
  rw [LinearMap.mem_ker,relations,Saturation.mem D c _ (Convexity.atlas_of_stein H) hM]
  constructor
  · intro e y
    let _ := structureAt c M y
    refine (show Saturation.localSpan (M := M) c (K • ⊤) y = part c (AnalyticSets.ext K) M y
      from Restriction.product_top D c M y H hM K).ge ?_
    apply (h.2 y _).mp
    rw [JetInterpolation.atPoint,morph_germ,e,ComplexStalk.at_zero]
  intro e
  apply FormalLifts.vanishes c
  intro y hy
  rw [← morph_germ]
  apply (h.2 y _).mpr
  exact (show Saturation.localSpan (M := M) c (K • ⊤) y = part c (AnalyticSets.ext K) M y
    from Restriction.product_top D c M y H hM K).le (e y)

include D c H hM in
theorem relations_eq (k : K.FG) :
    relations M K = K • (⊤ : Submodule (Coeff S ⊤) (Sec M ⊤)) :=
  Restriction.product_saturated D c H hM k
end Oka.Grauert.IdealFamily
