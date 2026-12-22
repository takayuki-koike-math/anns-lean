module

public import ANNSUedaBridge.DilationTube

/-! # ANNS IV.3.3. Homogeneous holomorphic sections and addition on overlaps. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Metric Homogeneous
open scoped ContDiff Manifold
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens X} {x : X} {n : ℕ}

open Functions
open scoped Functions Panels
namespace Dilation
variable (d : Dilation C)

theorem line_regular (f : space U) {t : ℂ} (h : d.act t x ∈ U) :
    AnalyticAt ℂ (fun z => lift f.val (d.act z x)) t :=
  d.line ((regular f).contMDiffAt (U.isOpen.mem_nhds h))

def part (n : ℕ) (h : V ≤ d.tube U) (f : space U) : space V :=
  ofFunction V (d.weight n (lift f.val)) (fun _ hx =>
    (d.hol_weight n ((regular f).contMDiffAt
      (U.isOpen.mem_nhds (d.center_mem (h hx))))).contMDiffWithinAt)

theorem part_apply (n : ℕ) (h : V ≤ d.tube U) (f : space U) (hx : x ∈ V) :
    ev x hx (d.part n h f) = coeff n (fun t => lift f.val (d.act t x)) := rfl

theorem part_add {W R T : Opens X} (n : ℕ)
    (f : space U) (g : space V) (k : space W)
    (e : ∀ y (hi : y ∈ U) (hj : y ∈ V) (ht : y ∈ W),ev y hi f + ev y hj g = ev y ht k)
    {P : Opens X} (i : P ≤ d.tube U) (j : R ≤ d.tube V) (l : T ≤ d.tube W)
    (hp : x ∈ P) (hr : x ∈ R) (ht : x ∈ T) :
    ev x hp (d.part n i f) + ev x hr (d.part n j g) = ev x ht (d.part n l k) := by
  have hu := d.center_mem (i hp)
  have hv := d.center_mem (j hr)
  have hw := d.center_mem (l ht)
  apply coeff_add (d.line_regular f hu) (d.line_regular g hv)
  have hh := (d.time x).continuousAt (x := 0)
  filter_upwards [hh (U.isOpen.mem_nhds hu),hh (V.isOpen.mem_nhds hv),
    hh (W.isOpen.mem_nhds hw)] with t hs hr ht
  exact (congrArg₂ (· + ·) (value f hs) (value g hr)).trans
    ((e _ hs hr ht).trans (value k ht).symm)

end Dilation
end
end ANNS.ChapterIV.JetTopology
