module

public import ANNS.ChapterIII.LocalSyncLog
public import ANNS.ChapterIII.LocalSyncSequence

/-! # III.2.72. Choosing compatible log charts from histories on a fixed manifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction Cartier Cartier.Pullback
open StrictBlowup.Descent
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened

open Marked Marked.Synchronization
attribute [local instance] Square.immersion
variable {R S T L G N Q P B : LocRingSpC} {n m k l : ℕ}
  {π : T ⟶ R} {ρ : L ⟶ S} {i : G ⟶ R} {j : G ⟶ S}
  {r : Route π k} {s : Route ρ l} {a : Pairs R S}

variable {A : FiniteIdeal R} {h : IsComplexManifold R}

/-- We need comparisons over the identity of a single space only. -/
def sameBase (R : LocRingSpC) : Comparisons R where
  relates i j := i = j
  precomp h q := congrArg (fun f => q ≫ f) h

theorem same_generated (R : LocRingSpC) : (sameBase R).Generated := by
  intro S i j k e _
  have t : i = j := e
  exact ⟨R,𝟙 _,𝟙 _,j,iso_open (Iso.refl _),iso_open (Iso.refl _),rfl,
    t.trans (Category.comp_id _).symm,(Category.comp_id _).symm⟩

theorem same_keeps (A : FiniteIdeal R) : (sameBase R).Keeps A := by
  intro S i j _ _ e
  exact congrArg (fun f => A.pull f) (show i = j from e)

/-- The comparison is only needed on the smaller open. The witnesses
may come from different choices of local bounds or compact sets. -/
theorem glue_histories (h : IsComplexManifold R) (A : FiniteIdeal R)
    (d : Dense A.ideal.supportᶜ)
    (accept : {T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → Route π k → Prop)
    (run : ∀ K : Set R.space, IsCompact K →
      ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      History (sameBase R) h ∅ K r ∧ r.Ends A 1 ∅ ∧ accept r)
    (cmp : ∀ {T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ R} {k l : ℕ}
        {r : Route π k} {s : Route ρ l}, accept r → accept s →
        Together (Pairs.self (sameBase R)) r s) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogModification A.ideal π := by
  have k := example_2_31_i h
  obtain ⟨V,b,c,t⟩ := compact_opens k
  choose T π m r w f e using fun i => run _ (c i)
  choose C u g q using fun i => retained_chart (w i) (same_generated R) (f i) d
    (V i) subset_closure
  have nested {i j : ℕ} (l : i ≤ j) : (C i).Included (C j) := by
    have a : (C i).region ≤ (C j).region := by rw [u,u]; exact b l
    have li : range (C i).incl.val.base ⊆ closure (V i : Set R.space) :=
      fun x hx => subset_closure (show x ∈ V i from (u i).le hx)
    have lj : range (C i).incl.val.base ⊆ closure (V j : Set R.space) :=
      li.trans (closure_mono (b l))
    obtain ⟨P,y,⟨D⟩,⟨E⟩⟩ := synchronized_squares (i := (C i).incl) (j := (C i).incl)
      (cmp (e i) (e j)) rfl ((w i).retains.mono li) ((w j).retains.mono lj)
    exact included_on (q i).some (q j).some a D E
  have v : LocalBlowups.Compatible C :=
    fun i j => ⟨max i j,nested (le_max_left _ _),nested (le_max_right _ _)⟩
  have cov : Covers C := by
    intro x
    obtain ⟨i,p⟩ := (t _ (isCompact_singleton (x := x))).exists
    exact ⟨i,by rw [u]; exact p (mem_singleton _)⟩
  obtain ⟨S,σ,z,_⟩ := v.log k (Components.manifold_reduced h) cov
    (analytic_support _ A.finite) (smooth_off h _) (I := A.ideal) rfl (fun j => from_log (g j))
  exact ⟨S,σ,z⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
