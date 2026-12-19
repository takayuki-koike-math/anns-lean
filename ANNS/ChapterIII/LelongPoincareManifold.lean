module

public import ANNS.ChapterIII.LelongPoincareIdentity
public import ANNS.ChapterIII.WeilIntegration

/-! # ANNS III.2.99. The global Lelong–Poincaré formula for a holomorphic function on a complex manifold -/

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

def Regular (f : Sections R.space ⊤) : Prop :=
  ∀ x : R.space,∃ y ∈ connectedComponent x,value f y ≠ 0

def div (f : Sections R.space ⊤) (hf : Regular f) :=
  zeroDivisor h ((regular_section h f).mpr hf)

structure Formula (f : Sections R.space ⊤) (hf : Regular f)
    (T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))) : Prop where
  divisor : IsDivisorIntegral h a C K (div h f hf) T₀
  log : ∀ q : R.space,let u := localValue h a q f
    LocallyIntegrableOn (realLog u) (domain h a q) volume ∧
      RepOn (domain h a q) (realLog u) (Poles.single ∘ u)
  chart : ∀ q : R.space,Matches h a C K T₀ q (ddc (logDistribution h a q f))
  closed : Closed h a C K ((n-1)*2) T₀
  positive : PositiveCurrent h a C K (n-1) T₀

variable {h a C K} {f : Sections R.space ⊤} {hf : Regular f}
    {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem of_divisor (ht : IsDivisorIntegral h a C K (div h f hf) T₀) :
    Formula h a C K f hf T₀ := by
  have hn := (regular_section h f).mpr hf
  exact ⟨ht,log_rep hn,ddc_matches hn ht,ht.closed,ht.positive (effective h hn)⟩

theorem formula_iff : Formula h a C K f hf T₀ ↔ IsDivisorIntegral h a C K (div h f hf) T₀ :=
  ⟨fun he ↦ he.divisor,of_divisor⟩

theorem Formula.unique (hu : Formula h a C K f hf T₀)
    {T' : StrongDual ℂ (Test h a C K ((n-1)*2))} (hv : Formula h a C K f hf T') :
    T₀ = T' := hu.divisor.unique hv.divisor

theorem Formula.coefficients (hu : Formula h a C K f hf T₀) (q : R.space)
    (S : CoeffCurrent (domain h a q)) :
    Matches h a C K T₀ q S ↔ S = ddc (logDistribution h a q f) :=
  ⟨fun hs ↦ hs.unique (hu.chart q),fun he ↦ he.symm ▸ hu.chart q⟩

variable (h a C K) (f) (hf : Regular f)

/-- Existence uses III.2.72 only through the construction of III.2.98. -/
theorem theorem_2_99 (input : DesingularizationInput) :
    ∃! T₀, Formula h a C K f hf T₀ := by
  simp only [formula_iff]
  exact DivisorCurrent.remark_2_98 h a C K input _

theorem of_sources (hs : ∀ P : Component R,(div h f hf).val P ≠ 0 →
    Nonempty (Source R P.val)) : ∃! T₀, Formula h a C K f hf T₀ := by
  simp only [formula_iff]
  exact DivisorCurrent.of_active_sources h a C K _ hs

theorem of_smooth (hs : ∀ P : Component R,(div h f hf).val P ≠ 0 →
    IsComplexManifold (subspace R P.val)) : ∃! T₀, Formula h a C K f hf T₀ := by
  simp only [formula_iff]
  exact DivisorCurrent.smooth h a C K _ hs

theorem of_small (hn : n ≤ 1) : ∃! T₀, Formula h a C K f hf T₀ := by
  simp only [formula_iff]
  exact DivisorCurrent.small h a C K hn _

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
