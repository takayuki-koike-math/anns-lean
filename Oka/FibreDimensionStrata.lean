module

public import Oka.FibreDimensionSlice

/-! Cartan–Remmert dimension strata on the source of an arbitrary holomorphic map, with no uniform dimension or properness hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

theorem above (f : X ⟶ Y) (d : ℕ) : AnalyticSubset X.A {x | d < dimension f x} := by
  induction d generalizing X Y with
  | zero => simpa only [Nat.cast_zero] using positive f
  | succ d ih =>
    apply local_reduction _ _ f
    intro W H g
    have e : {w | (d+1 : ℕ) < dimension g w} =
        ⋂ t : Coeff W.R ⊤, {w | d < dimension (sliced g t) w} := by
      ext w
      rw [mem_iInter]
      exact sliced_iff H g w d
    rw [e]
    exact AnalyticSets.arbitrary W.atlas _ fun t => ih (sliced g t)

theorem threshold (f : X ⟶ Y) (x : X) (d : ℕ) :
    (d+1 : ℕ) ≤ dimension f x ↔ d < dimension f x := by
  obtain ⟨n,t⟩ := finite f x
  rw [t,Nat.cast_le,Nat.cast_lt]
  exact Iff.rfl

def stratum (f : X ⟶ Y) (d : ℕ) : Set X := {x | d ≤ dimension f x}

theorem analytic (f : X ⟶ Y) (d : ℕ) : AnalyticSubset X.A (stratum f d) := by
  cases d with
  | zero =>
    have e : stratum f 0 = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n,t⟩ := finite f x
      change ((0 : ℕ) : _) ≤ dimension f x
      rw [t,Nat.cast_le]
      exact Nat.zero_le n
    rw [e]
    exact analytic_univ X.A
  | succ d =>
    rw [show stratum f (d+1) = {x | d < dimension f x} from
      Set.ext fun x => threshold f x d]
    exact above f d

theorem upper (f : X ⟶ Y) (x : X) : ∀ᶠ z in 𝓝 x, dimension f z ≤ dimension f x := by
  obtain ⟨d,t⟩ := finite f x
  rw [t]
  filter_upwards [(above f d).closed.isOpen_compl.eventually_mem
    (show x ∉ {z | d < dimension f z} from not_lt.mpr t.le)] with z hz
  exact le_of_not_gt hz
end Oka.Grauert.AnalyticSpace.FibreDimension
