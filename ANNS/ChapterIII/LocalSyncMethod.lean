module

public import ANNS.ChapterIII.LocalSyncFinish
public import ANNS.ChapterIII.SyncMethod

/-! # III.2.72. Selection from agreeing marked methods, with no fixed dimension bound -/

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

theorem same_mutual (R : LocRingSpC) : Mutual (Pairs.self (sameBase R)) := by
  refine ⟨same_generated R,?_⟩
  intro L i j k e _
  have t : j = i := e
  exact ⟨R,𝟙 _,𝟙 _,j,iso_open (Iso.refl _),iso_open (Iso.refl _),rfl,
    t.symm.trans (Category.comp_id _).symm,(Category.comp_id _).symm⟩

theorem same_rows (α : List (Set R.space)) :
    Rows (Pairs.self (sameBase R)) α α := by
  induction α with
  | nil => exact .nil
  | cons Z α ih =>
    refine .both ?_ ih
    intro S i j _ _ e
    rw [show i = j from e]

/-- Local choices of a marked method may vary with the compact set.
Only the one ideal and marking 1 on this manifold have to be solved. -/
theorem log_of_methods (h : IsComplexManifold R) (A : FiniteIdeal R)
    (d : Dense A.ideal.supportᶜ) (α : List (Set R.space))
    {ι : Type*} (M : ι → Method)
    (agree : ∀ i j, (M i).Agrees (M j))
    (solve : ∀ K : Set R.space, IsCompact K → ∃ i, (M i).Solves (sameBase R) h α A 1 K) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogModification A.ideal π := by
  apply glue_histories h A d (fun r => ∃ i, (M i).Run α A 1 r)
  · intro K hc
    obtain ⟨i,T,π,k,r,p,q⟩ := solve K hc
    exact ⟨T,π,k,r,q.mono (empty_subset _) (Subset.refl _),p.ends,i,p⟩
  intro T L π ρ k l r s a b
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact (agree i j).compare u v (by decide) (same_mutual R) (same_keeps A) (same_rows α)

/-- The resulting finite log maps form a nested sequence, even before
taking a subsequence. The initial smoothing need not have an SNC boundary. -/
theorem select_methods (p : Smoothing π) (α : List (Set T.space))
    {ι : Type*} (M : ι → Method) (agree : ∀ i j, (M i).Agrees (M j))
    (solve : ∀ K : Set T.space, IsCompact K →
      ∃ i, (M i).Solves (sameBase T) p.smooth α (liftedSingular p) 1 K) :
    Selected R := by
  obtain ⟨N,τ,v⟩ := log_of_methods p.smooth _ (lifted_dense p) α M agree solve
  exact select_log (finish_log p v)

theorem select_method (p : Smoothing π) {α : List (Set T.space)} {M : Method}
    (agree : M.Agrees M)
    (solve : ∀ K : Set T.space, IsCompact K →
      M.Solves (sameBase T) p.smooth α (liftedSingular p) 1 K) :
    Selected R :=
  select_methods p α (fun _ : Unit => M) (fun _ _ => agree) (fun K k => ⟨(),solve K k⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
