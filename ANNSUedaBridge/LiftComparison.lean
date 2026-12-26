module

public import ANNSUedaBridge.LiftKernel
public import ANNSUedaBridge.LiftPost

/-! # ANNS IV.8.8. Lifting a prescribed transverse comparison -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open JetTopology.FormalPrinciple.Change
open Tower JetStage
namespace ComparisonJet


variable {ι : Type} [SmallCategory ι] {r m μ : ℕ}

namespace Diagram

variable (D : Diagram ι r)

/-- Every kernel family of degree m+1, m positive, is represented by
equivariant homogeneous polynomials whose postcomposition is permitted. -/
def Represented : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ b : D.Family (m+1), D.InKernel m b →
    ∃ Q : ι → Poly r (m+1),
      D.Equivariant Q ∧ D.change Q (D.start (m+1)) = b ∧ D.Preserves Q

theorem improve (hM : D.LiftDirections) (hQ : D.Represented)
    (hm : 1 ≤ m) (i : m+1 ≤ μ) (u : D.T μ) (v : D.T (μ+1))
    (e : D.trunc (Nat.le_succ m |>.trans (i.trans (Nat.le_succ μ))) v.val =
      D.trunc (Nat.le_succ m |>.trans i) u.val) :
    ∃ y : D.T (μ+1), D.trunc (i.trans (Nat.le_succ μ)) y.val = D.trunc i u.val := by
  let a := D.restrict i u
  let b := D.restrict (i.trans (Nat.le_succ μ)) v
  have s : D.trunc (Nat.le_succ m) a.val = D.trunc (Nat.le_succ m) b.val :=
    (D.trunc_twice _ i u.val).trans
      (e.symm.trans (D.trunc_twice _ _ v.val).symm)
  obtain ⟨Q,hq,eq,hp⟩ := hQ m hm _ (D.difference hM hm a b s)
  have d : 1 < m+1 := Nat.succ_lt_succ hm
  refine ⟨D.corrected d (Nat.succ_pos μ) hq hp v,?_⟩
  change D.trunc (i.trans (Nat.le_succ μ)) (D.post Q v.val) = D.trunc i u.val
  rw [D.post_degree Q d.le _ v.property.2.1,eq]
  change b.val + (a.val - b.val) = a.val
  exact (add_comm b.val (a.val - b.val)).trans (sub_add_cancel a.val b.val)

/-- Start with any comparison one order higher. Match the prescribed jet
successively in degrees 2 through μ without changing its lower parts. -/
theorem match_through (hM : D.LiftDirections) (hQ : D.Represented)
    (u : D.T μ) (seed : D.T (μ+1)) (m : ℕ) (hm : 1 ≤ m) (i : m ≤ μ) :
    ∃ v : D.T (μ+1), D.trunc (i.trans (Nat.le_succ μ)) v.val = D.trunc i u.val := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact ⟨seed,(seed.property.2.1 _).trans (u.property.2.1 i).symm⟩
  | succ m hm ih =>
    obtain ⟨v,e⟩ := ih ((Nat.le_succ m).trans i)
    exact D.improve hM hQ hm i u v e

/-- Lemma IV.8.8. Nonemptiness in every positive order gives surjectivity
onto each prescribed natural comparison under the stated correction hypotheses. -/
theorem lemma_8_8 (hM : D.AffineLifts) (hQ : D.Represented)
    (hne : ∀ n, 1 ≤ n → Nonempty (D.T n)) (μ : ℕ) (hμ : 1 ≤ μ) :
    Function.Surjective (D.restrict (Nat.le_succ μ)) := by
  intro u
  obtain ⟨seed⟩ := hne (μ+1) (Nat.succ_pos μ)
  obtain ⟨v,e⟩ := D.match_through (D.directions_of_affine hM) hQ u seed μ hμ (le_refl μ)
  exact ⟨v,Subtype.ext (e.trans (D.trunc_self u.val))⟩

end Diagram

end ComparisonJet
end
end ANNS.ChapterIV
