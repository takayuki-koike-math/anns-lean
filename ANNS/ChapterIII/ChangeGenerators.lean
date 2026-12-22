module

public import ANNS.ChapterIII.SystemLelongNumber
public import ANNS.ChapterIII.GeneratorComparison
public import ANNS.ChapterIII.BoundedLelongShift

/-! # ANNS III.2.104. Same stalk ideal implies bounded difference on the complement of the common zeros -/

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

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {s : ι → Sections R.space U} {v : ι → R.space → ℂ}

variable {t : κ → Sections R.space V} {w : κ → R.space → ℂ}

def germIdealOf (s : ι → Sections R.space U) (hx : x ∈ U) : Ideal (LocalRing R x) :=
  Ideal.span (range fun i ↦ germAt R hx (s i))

omit [Fintype ι] in
theorem SystemValues.mapped (hs : SystemValues (R := R) s v) (hx : x ∈ U)
    {e : LocalRing R x ≃+* HolGerm (H n)} (he : Reads h a q x e) :
    ∃ hg : ∀ i,AnalyticAt ℂ (v i ∘ (a.coord q).symm) (a.coord q x),
      (germIdealOf (R := R) s hx).map e.toRingHom =
        Ideal.span (range fun i ↦ Oka.germAt (v i ∘ (a.coord q).symm) (a.coord q x) (hg i)) := by
  choose hg hj using fun i ↦ he hx (s i) (v i) (hs i)
  refine ⟨hg,?_⟩
  rw [germIdealOf,Ideal.map_span,← Set.range_comp]
  exact congrArg Ideal.span (congrArg Set.range (funext hj))

theorem SystemValues.bound (hs : SystemValues (R := R) s v) (ht : SystemValues (R := R) t w)
    (a : h.chart.atlas.Pure n) (hx : x ∈ U) (hy : x ∈ V)
    (he : germIdealOf (R := R) s hx ≤ germIdealOf (R := R) t hy) :
    ∃ M : ℝ,∀ᶠ y in 𝓝 x, system v y ≤ system w y + (M : WithBot ℝ) := by
  obtain ⟨e,hr⟩ := in_chart (h := h) (a.mem x)
  obtain ⟨hg,hg'⟩ := hs.mapped (h := h) hx hr
  obtain ⟨hp,hp'⟩ := ht.mapped (h := h) hy hr
  have hm := Ideal.map_mono (f := e.toRingHom) he
  rw [hg',hp'] at hm
  obtain ⟨M,hM⟩ := generator_bound (x := a.coord x x) (g := fun i ↦ v i ∘ (a.coord x).symm)
    (p := fun i ↦ w i ∘ (a.coord x).symm) hg hp hm
  refine ⟨M,?_⟩
  filter_upwards [((a.coord x).continuousAt (a.mem x)).eventually hM,
    (a.coord x).eventually_left_inverse (a.mem x)] with y h' hy'
  simpa only [system,Function.comp_apply,hy'] using h'

theorem SystemValues.change (hs : SystemValues (R := R) s v) (ht : SystemValues (R := R) t w)
    (a : h.chart.atlas.Pure n) (hx : x ∈ U) (hy : x ∈ V)
    (he : germIdealOf (R := R) s hx = germIdealOf (R := R) t hy) :
    h.chart.atlas.lelong (system v) x = h.chart.atlas.lelong (system w) x ∧
    ∃ M : ℝ,0 ≤ M ∧ ∀ᶠ y in 𝓝 x, system v y ≤ system w y + (M : WithBot ℝ) ∧
        system w y ≤ system v y + (M : WithBot ℝ) := by
  obtain ⟨L,hL⟩ := hs.bound (h := h) ht a hx hy he.le
  obtain ⟨N,hN⟩ := ht.bound (h := h) hs a hy hx he.ge
  refine ⟨lelong_bounded _ (hL.filter_mono nhdsWithin_le_nhds)
    (hN.filter_mono nhdsWithin_le_nhds),max 0 (max L N),le_max_left _ _,?_⟩
  filter_upwards [hL,hN] with y hl hn
  exact ⟨hl.trans (add_le_add_right (WithBot.coe_le_coe.mpr
    ((le_max_left _ _).trans (le_max_right _ _))) _),
    hn.trans (add_le_add_right (WithBot.coe_le_coe.mpr
    ((le_max_right _ _).trans (le_max_right _ _))) _)⟩

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
