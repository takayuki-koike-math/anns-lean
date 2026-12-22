module

public import ANNS.ChapterIII.PolarJets
public import ANNS.ChapterIII.KahlerCurve
public import ANNS.ChapterIII.SerreMetricExistence

/-! # ANNS V.4.6. The compact curve supplies its own Kähler metric -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J 1)
variable {ρ t a : J → J → X → ℂ}

open AnalyticGeometry.Intersection.CurveChange Metric
variable {v : J → S → ℂ} {p q : S → ℂ}

include P in
theorem pure_curve : B.atlas.Pure 1 := by
  intro z
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show z ∈ iSup P.U by rw [P.cover]; trivial)
  exact Atlas.dim_eq (B.admits (P.frame i)) (P.inside i hi)

variable {P}

/-- All analytic constructions up through (366), including a finite set
and the auxiliary cutoff. No metric or exceptional set is an input. -/
theorem curve_jets [T2Space X] [CompactSpace S] [PreconnectedSpace S]
    (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m) (hn : Obstructed P t m) :
    Nonempty (PolarJets B P m) := by
  let g := Tangent.Hermitian.choose (pure_curve B P)
  exact polar_jets g g.kahler_curve hm ht ho hn

end ANNS.ChapterIII.UedaLevi
