module

public import ANNSUedaBridge.RossiConsequences
public import ANNS.ChapterIII.AtlasLinearMaps

/-! # ANNS IV.6.15, arbitrary dimension. Ordinary germs in the local rings of a complex atlas -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

abbrev Ring (L : ComplexGeometry.Atlas X) (x : X) := LocalRing L.object x

def domain (L : ComplexGeometry.Atlas X) (f : X → ℂ) : Opens X :=
  ⟨{x | L.Good f x},isOpen_iff_mem_nhds.mpr fun _ hx => ComplexGeometry.Atlas.Good.near hx⟩

def germ (L : ComplexGeometry.Atlas X) (x : X) (f : X → ℂ) : Ring L x :=
  if hf : L.Good f x then
    germAt L.object (U:=domain L f) (x:=x) hf (L.ofGood _ f fun _ h => h)
  else 0

theorem germ_at (h : ∀ y ∈ U,L.Good f y) (hx : x ∈ U) :
    germ L x f = germAt L.object hx (L.ofGood U f h) := by
  let i : U ≤ domain L f := fun _ k => h _ k
  rw [germ,dite_eq_left (h x hx)]
  exact (germAt_res (R:=L.object) i hx (L.ofGood _ f fun _ k => k)).symm

theorem value_germ (hf : L.Good f x) :
    L.object.germValue x (germ L x f) = f x := by
  rw [germ,dite_eq_left hf]
  exact ComplexGeometry.Atlas.value (A:=L) (L.ofGood (domain L f) f (fun _ h => h)) ⟨x,hf⟩

theorem germ_congr (hf : L.Good f x) (e : f =ᶠ[𝓝 x] g) : germ L x f = germ L x g := by
  obtain ⟨W,r,o,v⟩ := mem_nhds_iff.mp (hf.near.and ((hf.congr e).near.and e))
  let U : Opens X := ⟨W,o⟩
  have a : ∀ y ∈ U,L.Good f y := fun _ h => (r h).1
  have b : ∀ y ∈ U,L.Good g y := fun _ h => (r h).2.1
  have m : L.ofGood U f a = L.ofGood U g b := by
    apply Subtype.ext
    exact funext fun y => (r y.property).2.2
  rw [germ_at a v,germ_at b v,m]

end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
