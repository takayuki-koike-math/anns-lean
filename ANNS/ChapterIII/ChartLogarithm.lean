module

public import ANNS.ChapterIII.LineCurrentTest
public import ANNS.ChapterIII.LogOfSquares
public import ANNS.ChapterIII.PshRepresentative

/-! # ANNS III.2.99. Integrability and plurisubharmonic representative of the logarithm in every chart -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation

variable {h a C K} {q : R.space} {f : Sections R.space ⊤}

theorem dense_log (hf : NonvanishingGerms (Along.Family.ofSection R f)) :
    (a.coord q).target ⊆ closure {z | Poles.single (localValue h a q f z) ≠ ⊥} := by
  intro z hz
  let c := a.coord q
  have hx := c.map_target hz
  rw [mem_closure_iff_frequently]
  by_contra he
  have hu : ∀ᶠ w in 𝓝 z,localValue h a q f w = 0 := by
    filter_upwards [not_frequently.mp he] with w hw
    by_contra hn
    apply hw
    rw [Poles.single,ite_eq_right hn]
    exact WithBot.coe_ne_bot
  apply hf (c.symm z)
  apply (interior_zeros h).mp
  apply mem_interior_iff_mem_nhds.mpr
  have ht : Tendsto c (𝓝 (c.symm z)) (𝓝 z) := by
    simpa only [c.right_inv hz] using (c.continuousAt hx).tendsto
  filter_upwards [ht.eventually hu,c.open_source.mem_nhds hx] with x he' hm
  exact (value_zero_iff (F := Along.Family.ofSection R f) (f := f)
    (fun _ ↦ Associated.refl _) ⟨x,trivial⟩).mpr
      (by
        change value f x = 0
        simpa only [localValue,Function.comp_apply,c,c.left_inv hm] using he')

theorem log_rep (hf : NonvanishingGerms (Along.Family.ofSection R f)) (q : R.space) :
    let u := localValue h a q f
    LocallyIntegrableOn (realLog u) (domain h a q) volume ∧
    RepOn (domain h a q) (realLog u) (Poles.single ∘ u) := by
  let u := localValue h a q f
  have hp := log_psh (a.coord q).open_target (analytic_value h a q f)
  have hh (z) (hz : z ∈ (a.coord q).target) :=
    hp.local_ball volume (a.coord q).open_target hz (dense_log hf hz)
  have he : realLog u = realValue (Poles.single ∘ u) := by
    funext z
    by_cases h : u z = 0 <;> simp [realLog,realValue,Poles.single,h]
  refine ⟨?_,hp,?_⟩
  · change LocallyIntegrableOn (realLog u) _ _
    rw [he]
    intro z hz
    obtain ⟨V,hV,_,_,hv⟩ := hh z hz
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hv⟩
  have ha : ∀ᵐ z ∂volume.restrict (domain h a q : Set (H n)),Poles.single (u z) ≠ ⊥ := by
    apply ae_from_local
    intro z hz
    obtain ⟨V,hV,_,hv,_⟩ := hh z hz
    exact ⟨V,hV,hv⟩
  filter_upwards [ha] with z hz
  change Poles.single (u z) = ↑(realLog u z)
  by_cases hn : u z = 0
  · simp [Poles.single,hn] at hz
  simp only [Poles.single,ite_eq_right hn,realLog]

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
