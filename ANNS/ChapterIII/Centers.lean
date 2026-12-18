module

public import ANNS.ChapterIII.UniversalBlowup
public import ANNS.ChapterIII.SingularLocus
public import ANNS.ChapterIII.HypersurfaceEquation
public import ANNS.ChapterIII.SmoothSubspace

/-! # ANNS III.2.71. Closed smooth centers, point centers and blow-ups of hypersurfaces. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open SmoothLocus AnalyticGeometry.Codimension LocalEquation

def Smooth (R : LocRingSpC) (Z : Set R.space) : Prop :=
  AnalyticSubset R Z ∧ ∀ p ∈ Z, ∃ n, At R Z p n

theorem point_smooth (h : IsComplexSpace R) (x : R.space) : Smooth R {x} := by
  have ha := one_analytic h x
  refine ⟨ha,?_⟩
  rintro p (rfl : p = x)
  let J := vanishing R {p}
  obtain ⟨he,hc,hr,_⟩ := Reduction.canonical h ha
  let : Nonempty (vanishing R {p}).object.space := ⟨(⟨p,he.ge rfl⟩ : J.base)⟩
  obtain ⟨q,n,hq⟩ := (SingularLocus.dense hc hr).nonempty
  exact ⟨n,q,he.le q.property,hq⟩

theorem invertible_hypersurface (ha : Hypersurface R A) :
    Modules.Invertible (vanishing R A).asModule := by
  apply invertible_iff_local.mpr
  intro p
  obtain ⟨U,hu,f,hf,_⟩ := exists_generator ha p
  exact ⟨U,hu,f,hf.regular ha,hf⟩

theorem codimension_one (ha : Hypersurface R A) (b : BlowsUp (vanishing R A) φ) :
    ∃ e : T ≅ R, e.hom = φ :=
  b.iso_of_invertible (invertible_hypersurface ha)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
