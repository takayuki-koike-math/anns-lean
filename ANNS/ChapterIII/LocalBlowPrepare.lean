module

public import ANNS.ChapterIII.LocalBlowSplit

/-! # ANNS III.2.71–72. Preparing the strict transform and finishing over the same exceptional fibers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}

/-- Delete components contained in the exceptional set. This does not
change the strict transform. -/
theorem Split.prepare_all (a : Split R W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      Smooth G (strict π W Z) := by
  let Z₁ := closure (Z \ W)
  have v : AnalyticSubset R Z₁ := strict_analytic (𝟙 R) h w z
  have l : Z₁ ⊆ Z := closure_minimal sdiff_subset (analytic_closed z)
  have e : Z₁ \ W = Z \ W :=
    Subset.antisymm (sdiff_subset_sdiff_left l) fun x hx => ⟨subset_closure hx,hx.2⟩
  have q : SmoothOutside R Z₁ W := by
    intro x hx b
    obtain ⟨n,t⟩ := s _ (l hx) b
    have m : ∀ᶠ y in 𝓝 x, y ∈ Z₁ ↔ y ∈ Z := by
      filter_upwards [(analytic_closed w).isOpen_compl.mem_nhds b] with y hy
      exact ⟨fun g => l g,fun g => subset_closure ⟨g,hy⟩⟩
    exact ⟨n,(SmoothLocus.congr m).mpr t⟩
  obtain ⟨G,π,m,g⟩ := a.prepare h hr w d v q (by rw [e])
  rw [strict,e] at g
  exact ⟨G,π,m,g⟩

/-- Once all remaining singularities lie over the original compact
pieces, finish without changing the map off their inverse image. -/
theorem Split.complete (a : Split R W) (w : AnalyticSubset R W) (l : W ⊆ Z)
    (m : ModificationByCenters π Z) (u : singular G ⊆ π.val.base ⁻¹' W) :
    ∃ (N : LocRingSpC) (ψ : N ⟶ G), ModificationByCenters ψ (π.val.base ⁻¹' W) ∧
      ModificationByCenters (ψ ≫ π) Z ∧ IsComplexManifold N := by
  have p := m.modification
  have d : Dense (π.val.base ⁻¹' W)ᶜ := p.dense.mono (preimage_mono (compl_subset_compl.mpr l))
  obtain ⟨N,ψ,b,g⟩ := (a.pull p.target p.proper).finish p.source p.sourceReduced
    (analytic_preimage w π) d u
  exact ⟨N,ψ,b,m.trans b Subset.rfl (preimage_mono l) p.analytic p.downstairs,g⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
