module

public import Oka.GlobalZerosConvex
public import Oka.Remmert

/-! A proper map to a Stein space has closed discrete image exactly when each point of the source has a compact open neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} (u : Map A B f)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B) (hf : IsProperMap f)

def CompactOpenCover (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ K : Set X, IsOpen K ∧ IsCompact K ∧ x ∈ K

include u a b H hf

theorem open_fibres (k : CompactOpenCover X) (y : Y) : IsOpen (Fiber f y) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨K,o,hk,xk⟩ := k x
  have hs := remmert u a b hf (clopen o hk.isClosed)
  have e := Convexity.finite_compact b H (hk.image f.hom.continuous) hs
  have l := (f.hom.continuous.tendsto x).eventually (finite_isolated e (f x))
  filter_upwards [o.mem_nhds xk,l] with z hz h
  exact (h (mem_image_of_mem _ hz)).trans hx

theorem proper_image :
    CompactOpenCover X ↔ Remmert.Isolated (range f) := by
  constructor
  · intro k y
    have o := open_fibres u a b H hf k y
    have e : y ∉ f '' (Fiber f y)ᶜ := by
      rintro ⟨x,hx,rfl⟩
      exact hx rfl
    filter_upwards [(hf.isClosedMap _ o.isClosed_compl).isOpen_compl.mem_nhds e] with z hz
    rintro ⟨x,rfl⟩
    exact by_contra fun h => hz ⟨x,h,rfl⟩
  intro d x
  refine ⟨f ⁻¹' {f x},?_,hf.isCompact_preimage isCompact_singleton,rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have e : f z = f x := hz
  filter_upwards [(f.hom.continuous.tendsto z).eventually (d (f z))] with w hw
  exact (hw (mem_range_self w)).trans e
end Oka.Grauert.GlobalZeros
