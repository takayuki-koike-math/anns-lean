module

public import Oka.CohomologyDoubleEuler
public import Oka.CohomologyDoubleActive

/-! Alternating sums in each of the two complex directions, for one given fibre degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 27000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {K : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {P : Finset τ} {R : Finset ι} {Q : Finset ℕ}
variable {u : τ → ℤ} {w : ι → ℤ}

theorem row_le (t : ProperTerms f K) (y : Y) (r : ι) (q : ℕ) :
    profile f K y r q ≤ dimension f (K.X r) q y :=
  ((Nat.le_add_right _ _).trans_eq (FibreMap.homology_balance (K.sc r)
    (t.proper r) (t.coherent r) y q)).trans
      ((Nat.le_add_left _ _).trans_eq (nullity (K.sc r).g (t.proper r) (t.coherent r) y q))

private theorem express {C : HomologicalComplex (ModuleCat.{0} ℂ) c}
    (m : ∀ r, FiniteDimensional ℂ ↥(C.X r)) (h : Alternates c w)
    {a b : ι → ℕ} (e : ∀ r ∉ R, b r = 0)
    (x : ∀ r, a r = Module.finrank ℂ ↥(C.homology r))
    (y : ∀ r, b r = Module.finrank ℂ ↥(C.X r)) :
    (∑ r ∈ R, w r * (a r : ℤ)) = ∑ r ∈ R, w r * (b r : ℤ) := by
  simp_rw [x,y]
  exact linear_euler m (fun r hr => (y r).symm.trans (e r hr)) h

theorem row_sum (t : ProperTerms f K) (h : Alternates c w)
    (e : ∀ r ∉ R, dimension f (K.X r) q y = 0) :
    (∑ r ∈ R, w r * (profile f K y r q : ℤ)) =
      ∑ r ∈ R, w r * (dimension f (K.X r) q y : ℤ) :=
  express (C := fibre f K q y) (a := fun r => profile f K y r q)
    (b := fun r => dimension f (K.X r) q y)
    (fun r => fibre_finite f (K.X r) q y (t.proper r) (t.coherent r)) h e
    (fun r => profile_eq f K y r q) (fun _ => rfl)

theorem column_sum (t : ProperFamily f A.X) (l : Alternates d u)
    (r : ι) (e : ∀ p ∉ P, dimension f ((A.X p).X r) q y = 0) :
    (∑ p ∈ P, u p * (sizes f A y p r q : ℤ)) =
      ∑ p ∈ P, u p * (profile f (A.X p) y r q : ℤ) :=
  express (C := vector f A r q y) (a := fun p => sizes f A y p r q)
    (b := fun p => profile f (A.X p) y r q) (fun p => (t.term p).finite_homology y r q) l
    (fun p a => Nat.eq_zero_of_le_zero ((row_le (t.term p) y r q).trans_eq (e p a)))
    (fun _ => rfl) (fun p => profile_eq f (A.X p) y r q)

theorem swap (u : τ → ℤ) (w : ι → ℤ) (P : Finset τ) (R : Finset ι) (h : τ → ι → ℤ) :
    (∑ p ∈ P, u p * ∑ r ∈ R, w r * h p r) = ∑ r ∈ R, w r * ∑ p ∈ P, u p * h p r := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
  rw [mul_left_comm]

theorem double_sum (t : ProperFamily f A.X) (l : Alternates d u) (h : Alternates c w)
    (e : ∀ p r, dimension f ((A.X p).X r) q y ≠ 0 → p ∈ P ∧ r ∈ R) :
    (∑ p ∈ P, u p * ∑ r ∈ R, w r * (sizes f A y p r q : ℤ)) =
      ∑ p ∈ P, u p * ∑ r ∈ R, w r * (dimension f ((A.X p).X r) q y : ℤ) := by
  have t₁ (r : ι) (p : τ) (a : p ∉ P) : dimension f ((A.X p).X r) q y = 0 :=
    Classical.byContradiction fun b => a (e p r b).1
  have t₂ (p : τ) (r : ι) (b : r ∉ R) : dimension f ((A.X p).X r) q y = 0 :=
    Classical.byContradiction fun a => b (e p r a).2
  rw [swap u w P R (fun p r => (sizes f A y p r q : ℤ))]
  simp_rw [fun r => column_sum t l r (t₁ r)]
  rw [← swap u w P R (fun p r => (profile f (A.X p) y r q : ℤ))]
  simp_rw [fun p => row_sum (t.term p) h (t₂ p)]
end Oka.Grauert.AnalyticSpace.Cohomology.Double
