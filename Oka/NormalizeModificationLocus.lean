module

public import Oka.NormalizeIsomorphismLocus
public import Oka.NormalizeModificationConnected

/-! The isomorphism locus of a modification and the obstruction over a normal point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable (h : IsModification u)

namespace IsModification

include h

theorem dense_preimage_iso : Dense (j ⁻¹' (isoOpen u : Set X)) := by
  obtain ⟨U,d,e⟩ := h.generic
  have b : ∀ x ∈ U, DescendsAt u x := fun _ i => chart_descends u h.onto e i
  exact d.mono fun _ i => ⟨U,i,(full_open h.onto b).onto,e⟩

theorem dense_iso : Dense (isoOpen u : Set X) := by
  intro x
  obtain ⟨y,rfl⟩ := h.onto x
  apply mem_closure_iff.mpr
  intro S o i
  obtain ⟨z,hz,l⟩ := h.dense_preimage_iso.inter_open_nonempty _
    (o.preimage h.proper.continuous) ⟨y,i⟩
  exact ⟨j z,hz,l⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem analytic_exceptional : AnalyticSubset A {x | ¬IsoNear u x} :=
  noniso_analytic h.target h.source u h.proper h.onto

theorem iso_iff_finite (n : NormalAt A p) : IsoNear u p ↔ (Fiber j p).Finite :=
  (isoNear_iff h.target h.source u h.proper h.onto).trans (and_iff_right (h.descends n))

theorem chart (n : ∀ x ∈ U, NormalAt A x) (e : ∀ x ∈ U, (Fiber j x).Finite) :
    Chart (onOpen B (pre j U)) (onOpen A U) (Locality.part j U) :=
  chart_of_descent h.onto h.proper (fun x i => h.descends (n x i)) e

end IsModification
end Oka.Grauert.Normalize
