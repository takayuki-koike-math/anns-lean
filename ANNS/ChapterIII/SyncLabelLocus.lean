module

public import ANNS.ChapterIII.SyncDatedHistories

/-! # ANNS III.2.71–72. Global support of each rationally indexed blowup -/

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

/-- The image in the original space of the center with label t.
Only the retained interiors contribute. -/
def locus (t : ℚ) : Set R.space :=
  {x | ∃ n, x ∈ range (incl D n).val.base ∧
    ∃ b, (t,b) ∈ list D a n ∧ x ∈ b.support}

theorem mem_locus {x : R.space} (h : x ∈ range (incl D n).val.base) :
    x ∈ locus D a d₀ ↔ ∃ b, (d₀,b) ∈ list D a n ∧ x ∈ b.support := by
  refine ⟨?_,fun v => ⟨n,h,v⟩⟩
  rintro ⟨m,l,b,u,t⟩
  have v : x ∈ range (incl D (min m n)).val.base := by
    rcases le_total m n with g|g
    · rw [min_eq_left g]; exact l
    · rw [min_eq_right g]; exact h
  have e : Event.visible (incl D (min m n)) b := by
    obtain ⟨y,rfl⟩ := v
    exact ⟨y,t⟩
  obtain ⟨c,f,_,g⟩ := occurrence D a (mono D (min_le_left m n)) (mono D (min_le_right m n)) u e
  exact ⟨c,f,(Event.support_on g v).mp t⟩

theorem at_label (s : (d₀,a₀) ∈ list D a n) {x : R.space}
    (h : x ∈ range (incl D n).val.base) :
    x ∈ locus D a d₀ ↔ x ∈ a₀.support := by
  rw [mem_locus D a h]
  refine ⟨?_,fun t => ⟨_,s,t⟩⟩
  rintro ⟨b,u,l⟩
  obtain rfl := (ordered D a n).unique s u
  exact l

theorem singular_locus (t : ℚ) : locus D a t ⊆ singular R := by
  rintro x ⟨n,_,b,u,l⟩
  exact supported D a n u l

theorem relevant (h : range i.val.base ⊆ range (incl D n).val.base) :
    (i.val.base ⁻¹' locus D a d₀).Nonempty ↔
      d₀ ∈ (Event.selected i (list D a n)).map Prod.fst := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,u,g⟩ := (mem_locus D a (h ⟨x,rfl⟩)).mp hx
    exact List.mem_map.mpr ⟨(d₀,b),Event.mem_selected.mpr ⟨u,x,g⟩,rfl⟩
  · intro l
    obtain ⟨⟨t,b⟩,u,rfl⟩ := List.mem_map.mp l
    obtain ⟨v,x,hx⟩ := Event.mem_selected.mp u
    exact ⟨x,(at_label D a v (h ⟨x,rfl⟩)).mpr hx⟩

theorem finite_labels (c : IsCompact K) :
    {t : ℚ | (K ∩ locus D a t).Nonempty}.Finite := by
  obtain ⟨n,h⟩ := cover D c
  refine (list D a n |>.map Prod.fst).finite_toSet.subset ?_
  rintro t ⟨x,l,u⟩
  obtain ⟨b,v,_⟩ := (mem_locus D a (h l)).mp u
  exact List.mem_map.mpr ⟨_,v,rfl⟩

theorem locally_finite : LocallyFinite (locus D a) := by
  intro x
  obtain ⟨n,v⟩ := point D x
  rw [image] at v
  exact ⟨D n,mem_interior_iff_mem_nhds.mp v,by
    simpa only [inter_comm] using finite_labels D a (D.isCompact n)⟩

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
