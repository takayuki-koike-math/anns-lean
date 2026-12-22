module

public import ANNS.ChapterIII.SyncUnchanged

/-! # ANNS III.2.71–72. The supports cover exactly the singular locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem union_eq : (⋃ t, locus D a t) = singular R := by
  refine Set.Subset.antisymm (iUnion_subset (singular_locus D a)) ?_
  intro x hx
  by_contra e
  obtain ⟨n,l⟩ := point D x
  rw [image] at l
  have c := (locally_finite D a).isClosed_iUnion (closed D a)
  let U : Opens R.space := ⟨interior (D n) ∩ (⋃ t, locus D a t)ᶜ,
    isOpen_interior.inter c.isOpen_compl⟩
  let i := inclusion R U
  have d : range i.val.base = (U : Set R.space) := OpenLift.incl_range _ _
  have f : range i.val.base ⊆ range (incl D n).val.base := by
    rw [image,d]
    exact inter_subset_left
  have g : ∀ t, i.val.base ⁻¹' locus D a t = ∅ := by
    intro t
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    exact (d.le ⟨y,rfl⟩).2 (mem_iUnion.mpr ⟨t,hy⟩)
  obtain ⟨s⟩ := unchanged D a f g
  obtain ⟨y,rfl⟩ := d.ge ⟨l,e⟩
  have hs : y ∈ i.val.base ⁻¹' singular R := hx
  rw [SingularLocus.preimage_open] at hs
  exact hs ((manifold_iff_nonSingular (space_out i a.log.modification.target)).mp
    (manifold s.lift a.log.smooth) y)

end Windows

/-- Every history in the exhaustion has strictly increasing labels. On
overlaps, deleting precisely the invisible occurrences gives identical
labels and corresponding centers, by `Windows.common`. -/
theorem indexed_resolution (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Desingularization π ∧
      ∃ (a : ResolutionAtlas π) (D : CompactExhaustion R.space),
        LocallyFinite (Windows.locus D a) ∧ (∀ t, IsClosed (Windows.locus D a t)) ∧
        (⋃ t, Windows.locus D a t) = singular R ∧
        ∀ K : Set R.space, IsCompact K → {t | (K ∩ Windows.locus D a t).Nonempty}.Finite := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := remark_2_30 h
  let D := CompactExhaustion.choice R.space
  obtain ⟨T,π,y,⟨a⟩⟩ := ordered_resolution h hr
  exact ⟨T,π,y,a,D,Windows.locally_finite D a,Windows.closed D a,Windows.union_eq D a,
    fun _ => Windows.finite_labels D a⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
