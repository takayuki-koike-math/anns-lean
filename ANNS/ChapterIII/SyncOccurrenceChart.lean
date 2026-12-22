module

public import ANNS.ChapterIII.SyncAdjacentCuts

/-! # ANNS III.2.71–72. The projections immediately before and after an occurrence -/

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

namespace AtCut

theorem before (x : AtCut D₀ atlas (LowerSet.Iio t₀) u)
    (h : (t₀,a₀) ∈ Windows.list D₀ atlas n) :
    Coincide (Windows.incl D₀ n) u.proj a₀.proj := by
  have q := x.full n
  rw [Windows.before D₀ atlas h] at q
  exact q

theorem after (y : AtCut D₀ atlas (LowerSet.Iic t₀) v)
    (h : (t₀,a₀) ∈ Windows.list D₀ atlas n) :
    Coincide (Windows.incl D₀ n) v.proj (a₀.blow ≫ a₀.proj) := by
  have e := (Windows.after D₀ atlas h).unchanged (Windows.small D₀ n) rfl
  exact (y.full n).trans e.symm

theorem present (x : AtCut D₀ atlas (LowerSet.Iio t₀) u)
    (h : (t₀,a₀) ∈ Windows.list D₀ atlas n) :
    ∃ A, Presents u.proj (Windows.incl D₀ n) a₀ A :=
  Presents.build (x.before h)

end AtCut

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

/-- The center is a subset of the global space immediately before the
blowup, defined without any chosen identifications of the local charts. -/
def center (t : ℚ) (u : Vertex R) : Set u.obj.space :=
  {z | ∃ n b A, (t,b) ∈ list D a n ∧ Presents u.proj (incl D n) b A ∧ z ∈ A}

theorem image_center (x : AtCut D a (LowerSet.Iio t₀) u) :
    u.proj.val.base '' center D a t₀ u = locus D a t₀ := by
  ext z
  constructor
  · rintro ⟨w,⟨n,b,A,l,p,g⟩,rfl⟩
    obtain ⟨f,e⟩ := p.projects.le ⟨w,g,rfl⟩
    exact (at_label D a l f).mpr e
  · rintro ⟨n,g,b,l,h⟩
    obtain ⟨A,p⟩ := x.present l
    obtain ⟨w,u,e⟩ := p.projects.ge ⟨g,h⟩
    exact ⟨w,⟨n,b,A,l,p,u⟩,e⟩

theorem center_subset (x : AtCut D a (LowerSet.Iio t₀) u) :
    center D a t₀ u ⊆ u.proj.val.base ⁻¹' singular R :=
  image_subset_iff.mp ((image_center D a x).le.trans (singular_locus D a _))

theorem misses (h : ¬ ∃ b, (t₀,b) ∈ list D a n) :
    (incl D n).val.base ⁻¹' locus D a t₀ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z v => ?_
  obtain ⟨b,l,_⟩ := (mem_locus D a (n := n) (x := (incl D n).val.base z) ⟨z,rfl⟩).mp v
  exact h ⟨b,l⟩

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
