module

public import ANNS.ChapterIII.DivisorPuncture

/-! # ANNS III.2.68. No hidden Cartier coefficient at an isolated point of codimension at least two -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Puncture

open Dimension
open scoped ENat

theorem trivial_at (h : IsComplexManifold R) (hd : 1 < localDim R x) (hx : x ∈ U)
    (f : (M R U)ˣ) (hf : ∀ p : U, p.val ≠ x → classAt R p f = 1) :
    classAt R ⟨x,hx⟩ f = 1 := by
  have he (p : U) (hp : p.val ≠ x) :=
    (unitMap_iff (atUnit R p f)).mp (trivial_iff.mp (hf p hp))
  change cl _ (atUnit R ⟨x,hx⟩ f) = 1
  apply trivial_iff.mpr
  rw [unitMap_iff,← map_inv]
  exact ⟨extends_meromorphic h hd hx f (fun p hp ↦ (he p hp).1),
    extends_meromorphic h hd hx f⁻¹ (fun p hp ↦ by rw [map_inv]; exact (he p hp).2)⟩

theorem compare (h : IsComplexManifold R) (hd : 1 < localDim R x) (hx : x ∈ U)
    {f g : (M R U)ˣ} (he : ∀ p : U, p.val ≠ x → classAt R p f = classAt R p g) :
    classAt R ⟨x,hx⟩ f = classAt R ⟨x,hx⟩ g := by
  have H := trivial_at h hd hx (f/g) (by
    intro p hp
    rw [map_div,div_eq_one,he p hp])
  rw [map_div,div_eq_one] at H
  exact H

theorem compare_sections (h : IsComplexManifold R) (hd : 1 < localDim R x)
    {s t : Section R U} (he : ∀ p : U, p.val ≠ x → s.val p = t.val p) : s = t := by
  apply Subtype.ext
  funext p
  by_cases hp : p.val = x
  · subst x
    obtain ⟨V,hv,i,f,hf⟩ := s.property p
    obtain ⟨W,hw,j,g,hg⟩ := t.property p
    rw [← show classAt R ⟨p.val,hv⟩ f = s.val p from hf ⟨p.val,hv⟩,
      ← show classAt R ⟨p.val,hw⟩ g = t.val p from hg ⟨p.val,hw⟩]
    apply compare h hd (show p.val ∈ V ⊓ W from ⟨hv,hw⟩)
      (f := resUnit inf_le_left f) (g := resUnit inf_le_right g)
    intro q hq
    exact (hf ⟨q.val,q.property.1⟩).trans ((he ⟨q.val,i.le q.property.1⟩ hq).trans
      (hg ⟨q.val,q.property.2⟩).symm)
  exact he p hp

end Puncture

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
