module

public import ANNS.ChapterIII.ComplexTube

/-! # ANNS III.2.56 on smooth analytic pairs of arbitrary pure dimensions

The cofinal strong deformation retractions come from I.8.4.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.AlgebraicTopology

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

variable {n : ℕ}

/-- Submanifold A in R, with retractions in R. -/
theorem smooth_neighborhoods (h : IsComplexManifold R) (hd : PureDim R n)
    (ha : AnalyticSubset R A)
    (s : IsComplexManifold (vanishing R A).object)
    (sd : PureDim (vanishing R A).object m) : Neighborhoods A := by
  have hs := smooth_ideal_tube h hd (vanishing R A) s sd (Homeomorph.refl _)
  change Neighborhoods (id '' (vanishing R A).support) at hs
  rwa [image_id,support_vanishing ha] at hs

/-- The neighborhood conclusion of III.2.56 in exactly the type of
`analytic_pair`. The containing space outside A need not be smooth. -/
theorem analytic_pair_smooth (ha : AnalyticSubset R A)
    (s : IsComplexManifold (vanishing R A).object)
    (sd : PureDim (vanishing R A).object n) {C : Set (vanishing R A).base}
    (hc : AnalyticSubset (vanishing R A).object C)
    (t : IsComplexManifold (vanishing (vanishing R A).object C).object)
    (td : PureDim (vanishing (vanishing R A).object C).object m) :
    Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C)) := by
  let e : (vanishing R A).object.space ≃ₜ A := Homeomorph.setCongr (support_vanishing ha)
  have he : (Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C) =
      e '' (vanishing (vanishing R A).object C).support := by
    rw [support_vanishing hc]
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      exact ⟨y,hy,Subtype.ext hxy⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,rfl⟩
  rw [he]
  exact smooth_ideal_tube s sd _ t td e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
