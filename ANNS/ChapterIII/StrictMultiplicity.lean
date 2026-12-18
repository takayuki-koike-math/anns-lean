module

public import ANNS.ChapterIII.StrictPrime
public import ANNS.ChapterIII.TransformOpen

/-! # ANNS III.2.70. On a nonexceptional component the coefficient is read without any choice of local equations. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable (h : IsComplexManifold R) (g : IsComplexManifold T)
    (f : Over φ A) (s : Small R A)

abbrev common (φ : T ⟶ R) (ha : AnalyticSubset R A) := T.restrict (above φ ha)

theorem over_iff (Z : Weil.Component (common φ f.analytic)) (P : Weil.Component R) :
    Weil.Over (incl φ f.analytic ≫ φ) Z P ↔
      Weil.Over (incl φ f.analytic) Z (liftPrime h g f s P) := by
  have e : (incl φ f.analytic).val.base ⁻¹' (liftPrime h g f s P).val =
      (incl φ f.analytic ≫ φ).val.base ⁻¹' P.val := by
    ext z
    exact strict_off φ P.closed (show φ.val.base z.val ∉ A from z.property)
  rw [Weil.Over,Weil.Over,e]

include g f in
theorem over_exists (Q : Weil.Component T) (he : ¬ Exceptional φ A Q) :
    ∃ Z : Weil.Component (common φ f.analytic), Weil.Over (incl φ f.analytic) Z Q := by
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp he
  let z : above φ f.analytic := ⟨y,hn⟩
  have hc := Weil.over_cover (incl φ f.analytic)
    (example_2_31_i (example_2_3_open g _)) (Weil.constant_manifold g) Q
  obtain ⟨Z,hZ,_⟩ := mem_iUnion₂.mp (hc.ge (show z ∈ (incl φ f.analytic).val.base ⁻¹' Q.val from hy))
  exact ⟨Z,hZ⟩

theorem lift_coeff (L : Weil.Divisor R) (P : Weil.Component R) :
    (transform h g (f.full g) L).val (liftPrime h g f s P) = L.val P := by
  obtain ⟨Z,hZ⟩ := over_exists g f _ (lift_nonexceptional h g f s P)
  let l := example_2_3_open g (above φ f.analytic)
  have := f.open_comp
  rw [← Weil.restrict_eq (incl φ f.analytic) (example_2_31_i l) f.source _ hZ,
    transform_compare h g l (f.full g)]
  exact Weil.restrict_eq _ _ f.target _ ((over_iff h g f s Z P).mpr hZ)

theorem zero_off (L : Weil.Divisor R) (Q : Weil.Component T) (he : ¬ Exceptional φ A Q)
    (hn : Q ∉ Set.range (liftPrime h g f s)) : (transform h g (f.full g) L).val Q = 0 := by
  obtain ⟨Z,hZ⟩ := over_exists g f Q he
  let l := example_2_3_open g (above φ f.analytic)
  have := f.open_comp
  rw [← Weil.restrict_eq (incl φ f.analytic) (example_2_31_i l) f.source _ hZ,
    transform_compare h g l (f.full g)]
  change Weil.coefficient (incl φ f.analytic ≫ φ) L Z = 0
  apply dite_eq_right
  rintro ⟨P,hP⟩
  exact hn ⟨P,Weil.over_unique _ (example_2_31_i l) f.source ((over_iff h g f s Z P).mp hP) hZ⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
