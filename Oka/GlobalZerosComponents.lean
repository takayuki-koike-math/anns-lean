module

public import Oka.GlobalZerosProper

/-! Compact open connected components, the Remmert reduction and the principal global Nullstellensatz for holomorphically convex spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (H : Convexity.Convex A) (a : Atlas A)

include H a

theorem cover_iff : Principal (unthick A) ↔ CompactOpenCover X := by
  rw [reduction_iff H a]
  obtain ⟨l,c,B,u,b,h,hf,s,_,_⟩ := Convexity.reduction H a
  rw [proper_image u a b h hf]
  constructor
  · intro d y
    filter_upwards [(isOpen_discrete ({y} : Set (Convexity.Space A))).mem_nhds rfl]
      with z hz _
    exact hz
  intro h
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [h z] with w hw
  exact (hw (s w)).trans hz

theorem component (k : Principal (unthick A)) (x : X) :
    connectedComponent x = Fiber (Convexity.π A) (Convexity.point A x) := by
  have d := (reduction_iff H a).mp k
  refine Set.Subset.antisymm ?_ ((Convexity.connected H a _).subset_connectedComponent rfl)
  intro y hy
  have e := (isConnected_connectedComponent (x := x)).isPreconnected.image
    (Convexity.point A) (Convexity.quotient A).continuous.continuousOn
  exact e.subsingleton (mem_image_of_mem _ hy) (mem_image_of_mem _ mem_connectedComponent)

theorem components_iff :
    Principal (unthick A) ↔ ∀ x : X, IsOpen (connectedComponent x) ∧
      IsCompact (connectedComponent x) := by
  constructor
  · intro k x
    have d := (reduction_iff H a).mp k
    rw [component H a k]
    exact ⟨(isOpen_discrete ({Convexity.point A x} : Set (Convexity.Space A))).preimage
      (Convexity.quotient A).continuous,Convexity.fibre_compact H _⟩
  intro k
  exact (cover_iff H a).mpr fun x => ⟨_,(k x).1,(k x).2,mem_connectedComponent⟩

theorem connected_iff [ConnectedSpace X] :
    Principal (unthick A) ↔ CompactSpace X := by
  constructor
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have e : (univ : Set X) = connectedComponent x :=
      Subset.antisymm (isConnected_univ.subset_connectedComponent (mem_univ _)) (subset_univ _)
    exact ⟨e.symm ▸ ((components_iff H a).mp h x).2⟩
  intro h
  exact (cover_iff H a).mpr fun x => ⟨univ,isOpen_univ,isCompact_univ,mem_univ x⟩
end Oka.Grauert.GlobalZeros
