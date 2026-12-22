module

public import ANNS.ChapterIII.SyncReweight

/-! # ANNS III.2.71–72. A higher residual order phase does not meet a lower bound -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
variable {P₁ P₂ : Method}
variable {A₁ M₁ : FiniteIdeal T} {B₁ H₂ : FiniteIdeal L}
    {A₂ : FiniteIdeal R} {B₂ : FiniteIdeal S} {d₁ d₂ : ℕ} {δ₀ : Dimension.Value}

/-- The other side has bounded residual order only on the marked locus.
That suffices to exclude this whole phase on the common charts. -/
theorem mix_missing (h : IsComplexManifold R) (hn : 0 < n) (t : d₂ < d₁)
    (v : ResidualBound H₁ n B d₂) (e : a.Keeps M H₁) (w : a.Keeps A B) :
    a.Fixed (locus (M.mix n A d₁).ideal (n*d₁)) ∅ := by
  have hd : 0 < d₁ := Nat.zero_lt_of_lt t
  intro G i j _ _ u
  rw [FiniteIdeal.locus_mix h hn hd,preimage_inter,e.order n u,w.order d₁ u,preimage_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact v _ hx.1 (locus_anti _ t hx.2)

theorem Method.Run.higher (x : P₁.Run α (M.mix n A d₁) (n*d₁) r)
    (g : a.Generated) (hn : 0 < n) (t : d₂ < d₁)
    (v : ResidualBound H₁ n B d₂) (e : a.Keeps M H₁) (w : a.Keeps A B) :
    Detached a r :=
  x.detached g (mix_missing x.manifold hn t v e w)

theorem ends_mul_unit (v : r.Ends M n ∅) (h : IsComplexManifold R)
    (e : ResidualBound (M*A) n A 0) : r.Ends (M*A) n ∅ := by
  obtain ⟨D,p,t⟩ := v
  refine ⟨_,p.multiply A,eq_empty_iff_forall_notMem.mpr ?_⟩
  have u : π.val.base '' locus D.ideal n ⊆ (univ : Set R.space)ᶜ := by
    rw [t,image_empty]
    exact empty_subset _
  intro x hx
  exact projected_unit h p (fun _ _ y => e.zero y) u ⟨x,hx,rfl⟩ (mem_univ _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
