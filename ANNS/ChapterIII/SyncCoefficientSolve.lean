module

public import ANNS.ChapterIII.SyncCoefficientRun

/-! # ANNS III.2.71–72. Solving the coefficient problem without assuming density -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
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
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}

theorem CoefficientRun.solve [Fintype ι] (c : CoefficientTransform A n M C)
    (u : Boundary (augmented M.ideal.support ℱ)) (v : Listing w)
    (sol : P₁.AtOrder d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (e : Γ.Generated) (m : Γ.Keeps M) (j : Γ.Keeps C) (l : Γ.Labels ℱ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      CoefficientRun P₁ n (w.map ℱ) M A C r ∧
        History Γ c.manifold (M.ideal.support ∪ covered (w.map ℱ)) K r := by
  let F := whole M.ideal.support (locus A.ideal (n+1))
  have f : Γ.Fixed (locus A.ideal (n+1)) := by
    rw [Equivalent.loci c.equivalent]
    exact j.order _
  have p : Γ.Fixed F := fixed_whole m.support f
  obtain ⟨b,t,d₀⟩ := whole_stage c.manifold c.equation
    (analytic_locus c.manifold A.finite (n+1))
  have a := (centre_iff c.manifold A.finite b.smooth).mpr (whole_subset _ _)
  have z : Respects R (M.ideal.support ∪ selected ℱ Finset.univ) F :=
    c.respects_cartier u b (whole_subset _ _)
  have q := c.up b a
  have den : Dense ((C.up b (c.along_coefficient b.smooth a)).pull
      (M.up b (c.along_contact a)).ideal.inclusionMap).ideal.supportᶜ := by
    apply q.dense_restriction
    change (M.up b t).ideal.support ⊆ closure ((M.up b t).ideal.support \
      locus (A.up b a).ideal (n+1))
    rw [d₀]
    exact closure_mono fun _ hx => ⟨subset_closure hx,
      fun y => hx.2 (a.locus_up c.manifold A.finite b y)⟩
  obtain ⟨T,π,k,r,x,y,h⟩ := SliceCall.of_dense q
    (u.augmented_up c.equation b (c.along_contact a) z) v.option sol hd hc
    (e.blow c.manifold b p) (m.up e c.manifold b p (c.along_contact a))
    (j.up e c.manifold b p (c.along_coefficient b.smooth a)) (l.after_blow e b p) den
  refine ⟨T,π ≫ 𝟙 R,1+k,(Route.blow b).comp r,
    .make c b a (boundary_closed u.forget w) ?_ y,?_⟩
  · rw [record_map]
    exact x
  rw [v.covered_eq]
  apply (History.blow b p z).comp
  rw [Route.boundary_blow,← u.augmented_preimage c.equation b (c.along_contact a)]
  rw [v.option.covered_eq] at h
  exact h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
