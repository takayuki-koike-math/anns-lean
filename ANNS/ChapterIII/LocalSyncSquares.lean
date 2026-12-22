module

public import ANNS.ChapterIII.LocalSyncDetached

/-! # III.2.72. A common full restriction for two synchronized routes -/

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

/-- The common open has to survive all chart restrictions. No smoothness
of the two bases and no equality of the two lengths are required. -/
theorem synchronized_squares [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val] (p : Together a r s)
    (e : a.relates i j) (h : Retains r (range i.val.base)) (g : Retains s (range j.val.base)) :
    ∃ (P : LocRingSpC) (q : P ⟶ G), Nonempty (Square i q π) ∧ Nonempty (Square j q ρ) := by
  induction p generalizing G with
  | @apart R S T L π ρ k l a r s v w =>
    obtain ⟨D⟩ := skipped_square v e h
    have c : (a.left π).flip.relates j D.lift := by
      change a.relates (D.lift ≫ π) j
      rw [D.on_id]
      exact e
    exact ⟨G,𝟙 _,⟨D⟩,skipped_square w c g⟩
  | @apartRev R S T L π ρ k l a r s w v =>
    obtain ⟨E⟩ := skipped_square w (i := j) (j := i) e g
    have c : (a.right ρ).relates i E.lift := by
      change a.relates i (E.lift ≫ ρ)
      rw [E.on_id]
      exact e
    exact ⟨G,𝟙 _,skipped_square v c h,⟨E⟩⟩
  | blow b c v => exact Pairs.common b c (v e)
  | @comp R S T L π ρ k l a r s N Q τ θ d m t u p q ih it =>
    obtain ⟨M,f,⟨D⟩,⟨E⟩⟩ := ih e h.1 g.1
    have w : (a.carry π ρ).relates D.lift E.lift := by
      change a.relates (D.lift ≫ π) (E.lift ≫ ρ)
      rw [D.comm,E.comm]
      exact a.precomp e f
    obtain ⟨V,b,⟨X⟩,⟨Y⟩⟩ := it w (h.2.mono D.full.le) (g.2.mono E.full.le)
    exact ⟨V,b ≫ f,⟨D.compose X⟩,⟨E.compose Y⟩⟩
  | @first R S T L π ρ k l a r s N τ d t v p ih =>
    obtain ⟨D⟩ := skipped_square v e h.1
    have c : (a.left π).relates D.lift j := by
      change a.relates (D.lift ≫ π) j
      rw [D.on_id]
      exact e
    obtain ⟨M,f,⟨X⟩,Y⟩ := ih c (h.2.mono D.full.le) g
    have H := D.compose X
    rw [Category.comp_id] at H
    exact ⟨M,f,⟨H⟩,Y⟩
  | @second R S T L π ρ k l a r s Q θ m u w p ih =>
    obtain ⟨E⟩ := skipped_square w (i := j) (j := i) e g.1
    have c : (a.right ρ).relates i E.lift := by
      change a.relates i (E.lift ≫ ρ)
      rw [E.on_id]
      exact e
    obtain ⟨M,f,X,⟨Y⟩⟩ := ih c h (g.2.mono E.full.le)
    have H := E.compose Y
    rw [Category.comp_id] at H
    exact ⟨M,f,X,⟨H⟩⟩

/-- Points of the left total space lying over the retained open admit
a lift to the original right total space, including exceptional fibers. -/
theorem local_of_squares {b : R ⟶ B} {c : S ⟶ B}
    (z : i ≫ b = j ≫ c) {q : P ⟶ G} (D : Square i q π) (E : Square j q ρ)
    {x : T.space} (hx : π.val.base x ∈ range i.val.base) :
    LocalLift (ρ ≫ c) (π ≫ b) x := by
  refine ⟨P,D.lift,E.lift,D.immersion,D.above hx,?_⟩
  rw [← Category.assoc,E.comm,Category.assoc,← z,← Category.assoc,← D.comm,Category.assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
