module

public import ANNSUedaBridge.JetRowExact
public import ANNSUedaBridge.ReducedPicard

/-! # ANNS IV.2.28. Cartan B for the finite jets on Stein opens in the center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology
open Oka.Grauert
open scoped Center.Layer

def jetRow (C : Set X) (n : ℕ) : ShortComplex (AbSheaf (TopCat.of C)) :=
  row (P := jets C (n+1)) (Q := jets C n) (Center.Layer.cutMap n) (Center.Layer.cut_regular n)

theorem jetRow_exact (C : Set X) (n : ℕ) : (jetRow C n).ShortExact :=
  short _ _ (Center.Layer.local_lift C n)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
    (hs : SteinOpen (Center.functions C) U)
include hr hc hs

/-- Cartan B on the center, applied to the successive conormal layers. -/
theorem layer_vanish (n q : ℕ) (hq : 0 < q) :
    Subsingleton (((Oka.Stein.Open.ab U).obj (degree C n).sheaf).H q) := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let _ : SecondCountableTopology C := Center.second_countable hc
  let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  exact hs.acyclic (Center.Layer.coherent A (Center.no_interior hr) hc n) q hq

theorem jets_vanish (n q : ℕ) (hq : 0 < q) :
    Subsingleton (((Oka.Stein.Open.ab U).obj (jets C n).sheaf).H q) := by
  induction n with
  | zero =>
    let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
    let _ : SecondCountableTopology C := Center.second_countable hc
    let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
    exact hs.acyclic (Center.atlas A hc).coherent q hq
  | succ n ih =>
    let T := (jetRow C n).map (Oka.Stein.Open.ab U)
    have e : T.ShortExact := Oka.Stein.Open.shortExact U (jetRow_exact C n)
    have ha : Subsingleton (T.X₁.H q) := layer_vanish hr hc hs n q hq
    have hb : Subsingleton (T.X₃.H q) := ih
    change Subsingleton (T.X₂.H q)
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := Sheaf.H.longSequence_exact₂ e x (hb.elim _ _)
    obtain ⟨b,rfl⟩ := Sheaf.H.longSequence_exact₂ e y (hb.elim _ _)
    rw [ha.elim a b]

end JetSystem
end
end ANNS.ChapterIV.JetTopology
