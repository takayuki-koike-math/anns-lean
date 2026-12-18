module

public import ANNS.ChapterIII.CrossingLocalForm
public import ANNS.ChapterIII.DivisorCanonicalZeros

/-! # ANNS III.2.69. Use smoothness of the actual global prime divisors, even when coefficients exceed one. -/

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

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open Principal Cartier Cartier.Twist

theorem normal_effective (h : IsComplexManifold R) {L : Weil.Divisor R} (hl : Weil.Effective L) :
    ∃ F : Along.Family R, ∃ hf : NonvanishingGerms F,
      zeroDivisor h hf = L ∧ zeros F = Weil.support L :=
  by
    obtain ⟨hd,e⟩ := zero_ofWeil h L hl
    exact ⟨_,_,e,(support h _).symm.trans (congrArg Weil.support e)⟩

theorem support_hypersurface (h : IsComplexManifold R) {L : Weil.Divisor R}
    (hl : Weil.Effective L) : Codimension.Hypersurface R (Weil.support L) := by
  obtain ⟨F,hf,_,he⟩ := normal_effective h hl
  rw [← he]
  exact zeros_hypersurface h hf

theorem component_iff (h : IsComplexManifold R) {L : Weil.Divisor R} (hl : Weil.Effective L) :
    A ∈ Components.components R (Weil.support L) ↔
      ∃ P : Weil.Component R, L.val P ≠ 0 ∧ P.val = A := by
  obtain ⟨F,hf,he,hs⟩ := normal_effective h hl
  rw [← hs,← he]
  constructor
  · intro hc
    let P : Weil.Component R := ⟨A,prime_component h hf hc⟩
    exact ⟨P,(amount_component h hf P).mpr hc,rfl⟩
  rintro ⟨P,hn,rfl⟩
  exact (amount_component h hf P).mp hn

theorem snc_iff (h : IsComplexManifold R) {L : Weil.Divisor R} (hl : Weil.Effective L) :
    HasSNC L ↔ (∀ x ∈ Weil.support L, NormalAt R (Weil.support L) x) ∧
      ∀ P : Weil.Component R, L.val P ≠ 0 → ∀ x ∈ P.val, ∃ n, SmoothLocus.At R P.val x n := by
  constructor
  · intro ha
    exact ⟨ha.2.1.2,fun P hp ↦ ha.2.2 _ ((component_iff h hl).mpr ⟨P,hp,rfl⟩)⟩
  rintro ⟨ha,hb⟩
  refine ⟨hl,⟨support_hypersurface h hl,ha⟩,fun B hB ↦ ?_⟩
  obtain ⟨P,hp,rfl⟩ := (component_iff h hl).mp hB
  exact hb P hp

theorem effective_monomial (h : IsComplexManifold R) {L : Weil.Divisor R}
    (hl : Weil.Effective L) (hn : Normal R (Weil.support L)) :
    ∃ F : Along.Family R, ∃ hf : NonvanishingGerms F, zeroDivisor h hf = L ∧
      ∀ x ∈ Weil.support L, MonomialAt R F x := by
  obtain ⟨F,hf,he,hs⟩ := normal_effective h hl
  exact ⟨F,hf,he,fun x hx ↦ (normal_iff F x).mp (by rw [hs];exact hn.2 x hx)⟩

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
