module

public import ANNS.ChapterIII.SyncOccurrenceChart

/-! # ANNS III.2.71–72. Descent of the actual center to the global space at the earlier cut -/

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
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}
variable {A₀ B₀ C₀ : LowerSet ℚ}
attribute [local instance] LocalBlowups.Chart.opened
variable {τ₀ : L ⟶ T} {p₁ : N ⟶ J}
    {x : AtCut D₀ atlas B₀ u} {y : AtCut D₀ atlas C₀ v}
variable {p : N ⟶ P} {j₀ : P ⟶ R} {A₂ B₂ : Set T.space}
variable {t₀ : ℚ} {X₀ : AtCut D₀ atlas (LowerSet.Iio t₀) u} {Y₀ : AtCut D₀ atlas (LowerSet.Iic t₀) v}

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem common_region {z : R.space}
    (l : z ∈ range (incl D n).val.base) (g : z ∈ range (incl D m).val.base) :
    z ∈ range (incl D (min n m)).val.base := by
  rcases le_total n m with h | h
  · rw [min_eq_left h]; exact l
  · rw [min_eq_right h]; exact g

theorem center_on (x : AtCut D a (LowerSet.Iio t₀) u)
    (h : (t₀,a₀) ∈ list D a n) {A : Set u.obj.space}
    (p : Presents u.proj (incl D n) a₀ A)
    {z : u.obj.space} (v : u.proj.val.base z ∈ range (incl D n).val.base) :
    z ∈ center D a t₀ u ↔ z ∈ A := by
  refine ⟨?_,fun e => ⟨n,a₀,A,h,p,e⟩⟩
  rintro ⟨m,b,B,g,s,w⟩
  obtain ⟨f,r⟩ := s.projects.le ⟨z,w,rfl⟩
  have l := common_region D f v
  have t : Event.visible (incl D (min m n)) b := by
    obtain ⟨y,e⟩ := l
    exact ⟨y,show (incl D (min m n)).val.base y ∈ b.support from e.symm ▸ r⟩
  have u₁ := mono D (min_le_left m n)
  have u₂ := mono D (min_le_right m n)
  have c := agree D a u₁ u₂ g h t
  exact (s.agree p x.centers.modification u₁ u₂ c l).mp w

theorem center_pull (x : AtCut D a (LowerSet.Iio t₀) u)
    (h : (t₀,a₀) ∈ list D a n)
    {q₀ : J ⟶ R.restrict (region D n)} (d : Square (incl D n) q₀ u.proj) (e : Square (incl D n) q₀ a₀.proj) :
    d.lift.val.base ⁻¹' center D a t₀ u = e.lift.val.base ⁻¹' a₀.center := by
  obtain ⟨A,p⟩ := x.present h
  rw [← p.pull x.centers.modification d e Subset.rfl]
  exact Set.ext fun z => center_on D a x h p (d.full.le ⟨z,rfl⟩)

theorem center_absent (x : AtCut D a (LowerSet.Iio t₀) u)
    (h : ¬ ∃ b, (t₀,b) ∈ list D a n)
    {q₀ : J ⟶ R.restrict (region D n)} (d : Square (incl D n) q₀ u.proj) :
    d.lift.val.base ⁻¹' center D a t₀ u = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  have v := (image_center D a x).le ⟨_,hz,rfl⟩
  have m : q₀.val.base z ∈ (incl D n).val.base ⁻¹' locus D a t₀ := by
    rw [mem_preimage,← d.point]
    exact v
  rw [misses D a h] at m
  exact notMem_empty _ m

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
