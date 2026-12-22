module

public import ANNS.ChapterIII.RungeRestrictionMap
public import ANNS.ChapterIII.MeromorphicIdentity
public import ANNS.ChapterIII.OhsawaComplement

/-! # ANNS III.2.179. Restriction to the complement does not identify different elements -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Cartier Cartier.Twist LocalEquation Fractions
variable {R : LocRingSpC} {J D : Cartier.Divisor R} {W : Opens R.space}

open KodairaEmbedding Ohsawa DivisorMetric
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable (P : Cartier.Divisor A.object) (hP : Effective P)

open CurveIndex
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) {D : Weil.Divisor A.object} (hD : Weil.Effective D)
local notation "Ω" => outside A D

omit [CompactSpace X] in
theorem restriction_injective : Injective (restriction hD) := by
  obtain ⟨x,hx⟩ := (outside_dense hD).nonempty
  have : PreconnectedSpace (⊤ : Opens A.object.space) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_univ (α:=X))
  have : Nontrivial (M A.object Ω) := by
    refine ⟨0,1,fun he => ?_⟩
    have hh : (0 : A.Ring Ω) = 1 :=
      incl_injective A.object Ω (by rw [map_zero,map_one]; exact he)
    exact zero_ne_one (congrArg (fun s : A.Ring Ω => s.val ⟨x,hx⟩) hh)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply meromorphic_injective (effectiveCartier hD)
  rw [map_zero]
  rcases zero_or_unit A.manifold (meromorphic (effectiveCartier hD) z) with h0|hu
  · exact h0
  exfalso
  apply (hu.map (res (R:=A.object) (V:=Ω) le_top)).ne_zero
  rw [← restriction_eq,hz,map_zero]

end ANNS.ChapterIII.CurveRunge
