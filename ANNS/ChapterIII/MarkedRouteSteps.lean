module

public import ANNS.ChapterIII.MarkedRoute

/-! # ANNS III.2.71–72. A global admissible sequence gives the resolution steps over the original locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}

namespace Route.Follow

theorem loci (f : r.Follow A n D) (h : IsComplexManifold R) :
    locus D.ideal n ⊆ π.val.base ⁻¹' locus A.ideal n := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f]
    exact (locus_open i A.ideal n).le
  | blow t =>
    obtain ⟨u,rfl⟩ := f
    exact u.locus_up h A.finite t
  | comp r s ih il =>
    obtain ⟨C,e,g⟩ := f
    exact (il g (r.manifold h)).trans (preimage_mono (ih e h))

theorem maximum (f : r.Follow A n D) (h : IsComplexManifold R) (w : MaximalOrder A.ideal n) :
    MaximalOrder D.ideal n := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f]
    exact w.pull i
  | blow t =>
    obtain ⟨u,rfl⟩ := f
    exact w.transform h A.finite t u
  | comp r s ih il =>
    obtain ⟨C,e,g⟩ := f
    exact il g (r.manifold h) (ih e h w)

theorem steps (f : r.Follow A n D) (h : IsComplexManifold R) (w : r.Unrestricted) :
    Steps π (locus A.ideal n) k := by
  induction r with
  | chart i => exact .iso w
  | blow t =>
    obtain ⟨u,_⟩ := f
    exact .single t (u.locus_subset t.smooth.1)
  | comp r s ih il =>
    obtain ⟨C,e,g⟩ := f
    obtain ⟨u,v⟩ := w
    exact (ih e h u).comp ((il g (r.manifold h) v).enlarge (e.loci h))

theorem modification (f : r.Follow A n D) (h : IsComplexManifold R) (w : r.Unrestricted)
    (hn : 0 < n) (ha : Dense A.ideal.supportᶜ) : Over π (locus A.ideal n) := by
  apply (f.steps h w).over (analytic_locus h A.finite n)
  exact ha.mono (compl_subset_compl.mpr ((locus_anti A.ideal hn).trans (locus_one _).le))

end Route.Follow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
