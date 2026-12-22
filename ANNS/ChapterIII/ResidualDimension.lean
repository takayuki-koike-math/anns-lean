module

public import ANNS.ChapterIII.SiuComponents
public import ANNS.ChapterIII.NoPrimeAtPoints
public import ANNS.ChapterIII.LocalComponentDimensions

/-! # ANNS III.2.103. Codimension two, including the empty upper levels on curves -/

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

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

theorem residual_iff (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (ha : AnalyticSubset R A) (he : interior A = ∅) :
    Modification.Small R A ↔ ∀ x ∈ A,2 ≤ atPoint R A x := by
  constructor
  · intro hs x hx
    obtain ⟨B,hb,hy,hd⟩ := realized_component (example_2_31_i h) ha hx
    have hp := codim_pos h ha he hx
    by_contra! hl
    have hc : atPoint R B x = 1 := by omega
    exact hs ⟨B,hb.1.1,hb.1.2.1,constant_codim (h := h) a hb.1.1 hb.1.2.1 hy hc⟩ hb.1.2.2
  intro hs P hp
  obtain ⟨x,hx⟩ := Weil.Component.nonempty P
  have hl := (hs x (hp hx)).trans (codim_mono (example_2_31_i h) P.property.1 ha hp hx)
  rw [P.property.2.2 _ hx] at hl
  omega

theorem residual_dim (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (ha : AnalyticSubset R A) (he : interior A = ∅) (hs : Modification.Small R A) :
    dim (vanishing R A).object + 2 ≤ (n : Value) := by
  have hl := (residual_iff h a ha he).mp hs
  by_cases hA : A.Nonempty
  · obtain ⟨x,hx⟩ := hA
    have hn := hl x hx
    rw [atPoint,constant_ambient (h := h) a] at hn
    have hd : dim (vanishing R A).object ≤ ((n-2 : ℕ) : Value) := by
      apply iSup_le
      intro p
      have hp := (support_vanishing ha).le p.property
      have hp' := hl p.val hp
      rw [atPoint,constant_ambient (h := h) a] at hp'
      rw [closed_germ,← cast_inside (example_2_31_i h) ha hp]
      exact_mod_cast (show Codimension.inside R A p.val ≤ n-2 by omega)
    apply (add_le_add_left hd 2).trans
    exact_mod_cast (show n-2+2 ≤ n by omega)
  have h0 : IsEmpty (vanishing R A).object.space :=
    ⟨fun p ↦ hA ⟨p.val,(support_vanishing ha).le p.property⟩⟩
  rw [Dimension.empty]
  simp

theorem residual_curve (h : IsComplexManifold R) (a : h.chart.atlas.Pure 1)
    (ha : AnalyticSubset R A) (he : interior A = ∅) (hs : Modification.Small R A) :
    A = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hl := (residual_iff h a ha he).mp hs x hx
  rw [atPoint,constant_ambient (h := h) a] at hl
  omega

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
