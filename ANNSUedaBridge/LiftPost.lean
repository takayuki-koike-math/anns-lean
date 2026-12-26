module

public import ANNSUedaBridge.LiftDiagram

/-! # ANNS IV.8.8. Equivariant postcomposition at finite order -/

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


variable {ι : Type} [SmallCategory ι] {r m n d : ℕ}

namespace Diagram

variable (D : Diagram ι r)

def Equivariant (Q : ι → Poly r d) : Prop :=
  ∀ {j k : ι} (a : j ⟶ k), Intertwines (D.matrix a).val (Q j) (Q k)

def change (Q : ι → Poly r d) (x : D.Family n) : D.Family n :=
  fun j => evaluate (Q j) (coeff (D.source.obj j) n) (x j)

def post (Q : ι → Poly r d) (x : D.Family n) : D.Family n :=
  x + D.change Q x

/-- The only permission needed for postcomposition is that of the new source
components. Naturality and preservation of the first jet are proved separately. -/
def Preserves (Q : ι → Poly r d) : Prop :=
  ∀ n, 1 ≤ n → ∀ x : D.T n, D.Permitted (D.post Q x.val)

theorem trunc_post (Q : ι → Poly r d) (h : m ≤ n) (x : D.Family n) :
    D.trunc h (D.post Q x) = D.post Q (D.trunc h x) := by
  funext j
  unfold post change trunc
  rw [Pi.add_apply,project_add,project_eval,Pi.add_apply]

theorem post_natural {Q : ι → Poly r d} (e : D.Equivariant Q)
    {x : D.Family n} (hx : D.Natural x) : D.Natural (D.post Q x) := by
  intro j k a
  unfold post change
  rw [Pi.add_apply,Pi.add_apply,reindex_add,reindex_eval,hx a,linear_add,(e a).eval]

theorem post_below (Q : ι → Poly r d) (hd : m < d) (h : m ≤ n) (hn : 1 ≤ n)
    {x : D.Family n} (hx : D.Fixed x) : D.trunc h (D.post Q x) = D.trunc h x := by
  rw [trunc_post]
  have z : D.change Q (D.trunc h x) = 0 := by
    funext j
    apply eval_below (Q j) hd
    unfold trunc
    rw [project_twice]
    exact D.zero_part hn hx j
  rw [post,z,add_zero]

theorem post_fixed (Q : ι → Poly r d) (hd : 1 < d) {x : D.Family n} (hx : D.Fixed x) :
    D.Fixed (D.post Q x) := by
  intro h
  rw [D.post_below Q hd h h hx,hx h]

/-- Compute the entire corrected d-jet. The argument x can have any higher order. -/
theorem post_degree (Q : ι → Poly r d) (hd : 1 ≤ d) (h : d ≤ n)
    {x : D.Family n} (hx : D.Fixed x) :
    D.trunc h (D.post Q x) = D.trunc h x + D.change Q (D.start d) := by
  rw [trunc_post,post]
  apply congrArg (D.trunc h x + ·)
  have e := D.trunc_fixed h hx
  funext j
  apply eval_first (Q j) hd (D.zero_part hd e j)
  · exact congrFun (D.trunc_start (Nat.zero_le d)) j |>.trans (D.generates j).zero
  · exact congrFun ((e hd).trans (D.trunc_start hd).symm) j

def corrected {Q : ι → Poly r d} (hd : 1 < d) (hn : 1 ≤ n)
    (e : D.Equivariant Q) (g : D.Preserves Q) (x : D.T n) : D.T n :=
  ⟨D.post Q x.val,g n hn x,D.post_fixed Q hd x.property.2.1,D.post_natural e x.property.2.2⟩

end Diagram

end ComparisonJet
end
end ANNS.ChapterIV
