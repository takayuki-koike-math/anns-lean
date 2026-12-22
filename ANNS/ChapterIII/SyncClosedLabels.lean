module

public import ANNS.ChapterIII.SyncLabelLocus

/-! # ANNS III.2.71–72. Closed images of centers from properness on compacta -/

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

theorem Retains.precenter (v : Retains r K) (c : IsCompact K) :
    ∀ a ∈ events r, IsCompact (a.proj.val.base ⁻¹' K) := by
  induction r with
  | chart i => simp [events]
  | blow b =>
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact c
  | comp r t ih it =>
    intro a ha
    rcases List.mem_append.mp ha with l | l
    · exact ih v.1 c _ l
    obtain ⟨b,u,rfl⟩ := List.mem_map.mp l
    exact it v.2 (v.1.compact c) _ u

theorem Retains.compact_support (v : Retains r K) (c : IsCompact K)
    {a : Event R} (l : a ∈ events r) : IsCompact (K ∩ a.support) := by
  rw [Event.support,← Set.image_preimage_inter]
  exact ((v.precenter c _ l).inter_right
    (analytic_closed a.stage.over.analytic)).image a.proj.val.base.hom.continuous

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem compact_part (t : ℚ) (c : IsCompact K) : IsCompact (K ∩ locus D a t) := by
  obtain ⟨n,h⟩ := cover D c
  rcases (K ∩ locus D a t).eq_empty_or_nonempty with e | ⟨x,f,g⟩
  · rw [e]; exact isCompact_empty
  obtain ⟨b,u,_⟩ := (mem_locus D a (h f)).mp g
  have e : K ∩ locus D a t = K ∩ b.support := by
    ext z
    exact and_congr_right fun j => at_label D a u (h j)
  rw [e]
  have v := ((a.run (compact D n)).control a.log.modification.target).1
  apply (v.mono (h.trans (small D n))).compact_support c
  rw [show events (a.seq (compact D n)).route = _ from (forget D a n).symm]
  exact List.mem_map.mpr ⟨_,u,rfl⟩

theorem closed (t : ℚ) : IsClosed (locus D a t) := by
  let _ := a.log.modification.target.hausdorff
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n,l⟩ := point D x
  rw [image] at l
  have o := (compact_part D a t (D.isCompact n)).isClosed.isOpen_compl
  have v := o.mem_nhds (x := x) (fun f => hx f.2)
  exact Filter.mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp l) v)
    (fun y u k => u.2 ⟨u.1,k⟩)

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
