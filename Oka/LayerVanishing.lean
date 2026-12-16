module

public import Oka.NilpotentLayers

/-! Vanishing and lifting on every embedded polyhedron by descending induction
along the finite part of the ideal filtration on this stage. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


variable [T2Space X]
include D in
theorem stage (P : Piece A) (H : IsStein A) (hm : Coherent R M) (q : ℕ) :
    Subsingleton (((Open.ab P.outer).obj (ab M)).H (q+1)) := by
  obtain ⟨N,hN⟩ := D.terminal M P.compact
  have h (n : ℕ) (k : ℕ) (hk : N ≤ k+n) :
      Subsingleton (((Open.ab P.outer).obj (ab (D.layer M k))).H (q+1)) := by
    induction n generalizing k with
    | zero =>
      apply flasque_acyclic
      constructor
      intro U V i
      apply (AddCommGrpCat.epi_iff_surjective _).mpr
      intro t
      refine ⟨0,?_⟩
      exact (hN k hk (Open.up P.outer V.unop) (fun _ hx => P.to_B (Open.up_le _ hx))).elim _ _
    | succ n ih =>
      let S := (D.seq (D.layer M k)).map (Open.ab P.outer)
      have hs : S.ShortExact := Open.shortExact _ (D.seq_exact _)
      have h1 : Subsingleton (S.X₁.H (q+1)) := ih (k+1) (by omega)
      have h3 : Subsingleton (S.X₃.H (q+1)) :=
        P.vanish H (D.graded_coherent (D.layer_coherent hm k)) q
      constructor
      intro a b
      obtain ⟨x,rfl⟩ := Sheaf.H.longSequence_exact₂ hs a (h3.elim _ _)
      obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₂ hs b (h3.elim _ _)
      rw [h1.elim x y]
  exact h N 0 (by omega)

def smaller (P : Piece A) : Piece A :=
  { P with
    R := P.r
    r := fun i => P.r i - 1
    room := fun _ => sub_lt_self _ one_pos
    away := fun x hx h => P.away x hx (fun i => (h i).trans (P.room i)) }

theorem stage_lift (P : Piece A) (H : IsStein A) (hm : Coherent R M) :
    Function.Surjective (aa (D.seq M).g P.inner) := by
  have h : Subsingleton (((Open.ab P.inner).obj (D.seq M).X₁).H 1) :=
    D.stage (smaller P) H (D.part_coherent hm) 0
  have hs := lift_of_vanish (Open.shortExact P.inner (D.seq_exact M)) h
  change Function.Surjective (aa (D.seq M).g (Open.up P.inner ⊤)) at hs
  rwa [le_antisymm (Open.up_le P.inner) (Open.up_top P.inner)] at hs

end Oka.Stein.Thickening
