module

public import ANNS.ChapterIII.ExclusiveComponents
public import ANNS.ChapterIII.OpenGermDimension

/-! # ANNS III.2.59. Every component of a pure codimension one set is a prime divisor -/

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

namespace Weil

open AnalyticGeometry.Codimension Dimension
open scoped ENat

open Components

def ConstantDim (R : LocRingSpC) := IsLocallyConstant (localDim R)

theorem constant_manifold (h : IsComplexManifold R) : ConstantDim R :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun p ↦
    (h.chart.dimension_locallyConstant.eventually_eq p).mono fun y hy ↦ by
      rw [local_modeled h.chart,local_modeled h.chart,hy]

theorem constant_pure (hn : Pure R n) : ConstantDim R :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun p ↦
    Eventually.of_forall fun y ↦ (hn.2 y).trans (hn.2 p).symm

theorem component_codim (h : IsComplexSpace R) (hd : ConstantDim R)
    (ha : AnalyticSubset R A) (hc : PureCodim R A n) (hb : B ∈ components R A) :
    PureCodim R B n := by
  intro p hp
  obtain ⟨q,hq,hb',he⟩ := exclusive h ha hb hp
    (show {y | localDim R y = localDim R p} ∈ 𝓝 p from IsLocallyConstant.eventually_eq hd p)
  have hq' : localDim R q = localDim R p := hq
  have e := hb.1.2.1.constant h hb.1.1 hp hb'
  rw [← hc q (hb.1.2.2 hb'),atPoint,atPoint,ambient,ambient,Codimension.inside,Codimension.inside,e,he,hq']

theorem component_prime (h : IsComplexSpace R) (hd : ConstantDim R)
    (ha : AnalyticSubset R A) (hc : PureCodim R A 1)
    (hb : B ∈ components R A) : IsPrimeDivisor R B :=
  ⟨hb.1.1,hb.1.2.1,component_codim h hd ha hc hb⟩

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

include i in
theorem constant_open (hd : ConstantDim T) : ConstantDim R := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have h : ContinuousAt i.val.base p := i.val.base.hom.continuous.continuousAt
  filter_upwards [h.eventually (IsLocallyConstant.eventually_eq hd _)] with y he
  exact (open_eq i y).symm.trans (he.trans (open_eq i p))

theorem atPoint_open (H : Set T.space) (p : R.space) :
    atPoint R (i.val.base ⁻¹' H) p = atPoint T H (i.val.base p) := by
  rw [atPoint,atPoint,ambient,ambient,Codimension.inside,Codimension.inside,open_eq i,Branches.open_dimension i]

theorem open_prime (h : IsComplexSpace R) (hd : ConstantDim T) (P : Component T)
    (hb : B ∈ components R (i.val.base ⁻¹' P.val)) : IsPrimeDivisor R B := by
  refine component_prime h (constant_open i hd) (analytic_preimage P.property.1 i) ?_ hb
  intro p hp
  rw [atPoint_open]
  exact P.property.2.2 _ hp

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
