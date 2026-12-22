module

public import ANNSUedaBridge.FormalClosedSwap
public import ANNS.ChapterIII.CompareIdeals
public import ANNS.ChapterIII.ExtendedGenerators
public import ANNS.ChapterIII.ClosedComplexSpace
public import ANNS.ChapterIII.IdentityCharts
public import ANNSUedaBridge.FormalSpaceCategory

/-! # ANNS IV.2.17. The quotients by powers of the extended intrinsic ideal are analytic -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open Cartier.Pullback

theorem image_thick (J D : DefiningIdeal R) (n : ℕ) :
    imageIdeal J (thick D n) = thick (imageIdeal J D) n := by
  apply DefiningIdeal.ext_stalk
  intro p
  unfold imageIdeal thick
  rw [power_at,extended_stalk,extended_stalk,power_at,Ideal.map_pow]

/-- The ideal used for the filtration on Y inherited from X. In general
the intrinsic ideal of Y can be strictly larger. -/
abbrev inherited (J : DefiningIdeal R) : DefiningIdeal J.object :=
  imageIdeal J (Intrinsic.ideal R)

theorem inherited_le (J : DefiningIdeal R) (p : J.base) :
    (inherited J).atPoint p ≤ (Intrinsic.ideal J.object).atPoint p := by
  unfold inherited imageIdeal
  rw [extended_stalk,Ideal.map_le_iff_le_comap]
  exact ((Intrinsic.ideal J.object).pulls_germs _ _).mp
    (Intrinsic.preserve J.inclusionMap) p

def powerIso (J D : DefiningIdeal R) (n : ℕ) :
    (thick (imageIdeal J D) n).object ≅ (imageIdeal (thick D n) J).object :=
  eqToIso (congrArg DefiningIdeal.object (image_thick J D n).symm) ≪≫ swap J (thick D n)

theorem analytic (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (n : ℕ) : IsComplexSpace (thick (inherited J) n).object := by
  let e := powerIso J (Intrinsic.ideal R) n
  let _ := Modification.iso_open e
  exact Resolution.IdentityGluing.space_out e.hom
    (DefiningIdeal.closed_space _ (h.finite n) (Resolution.extend_finite _ hj))

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
