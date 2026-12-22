module

public import ANNS.ChapterIII.MonomialSliceBasis

/-! # ANNS III.2.71–72. Induced simple normal crossings on a distinguished hypersurface. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

theorem Boundary.on_slice [Finite ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) : Boundary (inverse M.ideal.inclusionMap D) := by
  apply (boundary_iff_basis _).mpr
  refine ⟨w.manifold b.manifold,fun i => analytic_preimage (b.forget.analytic i) _,?_⟩
  intro q
  obtain ⟨d,h⟩ := (w.divisor_at b.manifold q.property).1
  obtain ⟨a⟩ := b.charts q.val
  obtain ⟨t⟩ := a.basis
  have e := t.dim.unique h.1
  have z : LocalBasis (augmented M.ideal.support D) q.val (d+1) := e ▸ t
  exact ⟨d,z.section_basis b w q⟩

theorem Boundary.slice_simple [Fintype ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) : Simple M.ideal.object
      (M.ideal.inclusionMap.val.base ⁻¹' selected D Finset.univ) := by
  rw [← selected_inverse]
  exact (b.on_slice w).simple _

theorem Boundary.slice_strata [Finite ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (hc : C.Nonempty) :
    Smooth M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' stratum D C) ∧
    PureCodim M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' stratum D C) C.card := by
  have e : M.ideal.inclusionMap.val.base ⁻¹' stratum D C =
      stratum (inverse M.ideal.inclusionMap D) C := by ext; rfl
  rw [e]
  exact (b.on_slice w).regular hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
