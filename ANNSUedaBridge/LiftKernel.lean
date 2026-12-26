module

public import ANNSUedaBridge.LiftDiagram

/-! # ANNS IV.8.8. The first difference lies in the prescribed kernel -/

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


variable {ι : Type} [SmallCategory ι] {r m n : ℕ} {R : Type} [CommRing R]

theorem linear_mul (T U : Matrix (Fin r) (Fin r) ℂ) (c : ℂ →+* R) (x : Fin r → R) :
    linear (T * U) c x = linear T c (linear U c x) := by
  funext i
  simp only [linear,Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem linear_one (c : ℂ →+* R) (x : Fin r → R) :
    linear (1 : Matrix (Fin r) (Fin r) ℂ) c x = x := by
  funext i
  simp [linear,Matrix.one_apply,apply_ite c]

theorem linear_cancel (T : (Matrix (Fin r) (Fin r) ℂ)ˣ) (c : ℂ →+* R)
    (x y : Fin r → R) :
    linear T.inv c x - y = 0 ↔ x = linear T.val c y := by
  rw [sub_eq_zero]
  constructor
  · intro e
    rw [← e,← linear_mul,T.val_inv,linear_one]
  · intro e
    rw [e,← linear_mul,T.inv_val,linear_one]

namespace Diagram

variable (D : Diagram ι r)

/-- Permissible lifts of the specified component before imposing naturality
at the next order. -/
def componentLifts (u : D.T m) (j : ι) : Set (Tuple (D.source.obj j) r (m+1)) :=
  {x | project (D.source.obj j) (Nat.le_succ m) x = u.val j ∧
    ∃ g : D.group j, x = reindex g.val.asIso.inv (m+1) (D.start (m+1) j)}

/-- Each set of permissible lifts is a nonempty translate of its given complex
space of corrections. The chosen origin may depend on the lower comparison. -/
def AffineLifts : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (u : D.T m) (j : ι), j ∈ D.independent →
    ∃ z : Tuple (D.source.obj j) r (m+1), ∀ x,
      x ∈ D.componentLifts u j ↔ x - z ∈ D.directions j (m+1)

/-- The part of the affine-space hypothesis used here. Two permissible lifts
of the same natural lower comparison differ in the specified directions. -/
def LiftDirections : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (u : D.T m) (x y : D.Family (m+1)),
    D.Permitted x → D.Permitted y →
    D.trunc (Nat.le_succ m) x = u.val → D.trunc (Nat.le_succ m) y = u.val →
    ∀ j ∈ D.independent, x j - y j ∈ D.directions j (m+1)

theorem directions_of_affine (h : D.AffineLifts) : D.LiftDirections := by
  intro m hm u x y hx hy ex ey j hj
  obtain ⟨z,hz⟩ := h m hm u j hj
  have a := (hz (x j)).mp ⟨congrFun ex j,hx j hj⟩
  have b := (hz (y j)).mp ⟨congrFun ey j,hy j hj⟩
  simpa only [sub_sub_sub_cancel_right] using (D.directions j (m+1)).sub_mem a b

/-- The normalized coboundary in the transverse frame at the source. -/
def delta (b : D.Family n) {j k : ι} (a : j ⟶ k) : Tuple (D.source.obj j) r n :=
  linear (D.matrix a).inv (coeff (D.source.obj j) n) (reindex (D.source.map a) n (b k)) - b j

theorem delta_zero (b : D.Family n) {j k : ι} (a : j ⟶ k) :
    D.delta b a = 0 ↔ reindex (D.source.map a) n (b k) =
      linear (D.matrix a).val (coeff (D.source.obj j) n) (b j) :=
  linear_cancel _ _ _ _

/-- The degree-(m+1) layer in global jet coordinates. Its vanishing under
truncation expresses membership in the degree sheaf. -/
def InKernel (m : ℕ) (b : D.Family (m+1)) : Prop :=
  D.trunc (Nat.le_succ m) b = 0 ∧
    (∀ j ∈ D.independent, b j ∈ D.directions j (m+1)) ∧
    ∀ {j k : ι} (a : j ⟶ k), D.delta b a = 0

theorem difference (hD : D.LiftDirections) (hm : 1 ≤ m) (x y : D.T (m+1))
    (e : D.trunc (Nat.le_succ m) x.val = D.trunc (Nat.le_succ m) y.val) :
    D.InKernel m (x.val - y.val) := by
  refine ⟨?_,hD m hm (D.restrict (Nat.le_succ m) y) x.val y.val
    x.property.1 y.property.1 e rfl,?_⟩
  · funext j
    exact (project_sub _ _ _).trans (sub_eq_zero.mpr (congrFun e j))
  · intro j k a
    apply (D.delta_zero _ a).mpr
    rw [Pi.sub_apply,Pi.sub_apply,reindex_sub,linear_sub,x.property.2.2 a,y.property.2.2 a]

end Diagram

end ComparisonJet
end
end ANNS.ChapterIV
