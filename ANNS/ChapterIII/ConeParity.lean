module

public import ANNS.ChapterIII.ConeNotCartier

/-! # ANNS III.2.68. Exactly the even integral multiples of the punctured line extend as Cartier data at the vertex -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

theorem even_iff {Ω : Opens X.space} (h : vertex ∈ Ω) (m : ℤ) :
    (∃ d : Section X Ω, Represents d m) ↔ 2 ∣ m := by
  constructor
  · rintro ⟨d,hd⟩
    by_contra hn
    have he := hd.div ((double_equation Ω).zpow (m / 2))
    have e : m - 2 * (m / 2) = 1 := by omega
    rw [e] at he
    exact not_cartier h _ he
  rintro ⟨k,rfl⟩
  exact ⟨_,(double_equation Ω).zpow k⟩

theorem principal_iff {Ω : Opens X.space} (h : vertex ∈ Ω) (m : ℤ) :
    (∃ f : (M X Ω)ˣ, ∀ p : Ω, p.val ≠ vertex → classAt X p f = transverse p.val ^ m) ↔
      2 ∣ m := by
  constructor
  · rintro ⟨f,hf⟩
    exact (even_iff h m).mp ⟨principal X Ω f,hf⟩
  rintro ⟨k,rfl⟩
  refine ⟨(resUnit le_top (liftUnit (regular_coordinate 0))) ^ k,?_⟩
  intro p hp
  rw [map_zpow]
  exact ((double_equation Ω).zpow k) p hp

theorem global_even_iff (m : ℤ) :
    (∃ d : Divisor X, Represents d m) ↔ 2 ∣ m :=
  even_iff trivial m

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
