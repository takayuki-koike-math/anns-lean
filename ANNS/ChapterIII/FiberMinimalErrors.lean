module

public import ANNS.ChapterIII.FiberGoodDistance

/-! # ANNS III.2.207–208. The errors εₙ on a fixed good covering have the intrinsic lower rate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2220000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}

def twist (a : Edges U Torus) (m : ℕ) := (-(m:ℤ)) • a
def error (a : Edges U Torus) (m : ℕ) := distance U (transition (twist a m))

theorem twisted (ha : Closed a) (m : ℕ) : Closed (twist a m) := closed_power ha _

theorem nonzero {G : Type} [AddCommGroup G] {c : G} (h : ¬ IsOfFinAddOrder c)
    (p : 0 < m) : (m:ℤ) • c ≠ 0 := by
  rw [Nat.cast_smul_eq_nsmul]
  intro e
  have k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr e
  rw [addOrderOf_eq_zero_iff.mpr h,zero_dvd_iff] at k
  exact p.ne' k

variable (hu : iSup U = ⊤) (ha : Closed a) (hn : ¬ IsOfFinAddOrder (classOf hu a ha))

include hn in
theorem errors : Rate.Data (error a) := by
  constructor
  · intro m hm
    refine lt_of_le_of_ne (distance_nonneg (unitary (twist a m))) ?_
    intro e
    have h := class_zero_of_distance hu (twisted ha m) e.symm
    rw [show classOf hu _ (twisted ha m) = _ from class_power hu ha (-(m:ℤ)),
      neg_smul,neg_eq_zero] at h
    exact nonzero hn hm h
  exact ⟨2,by norm_num,fun m _ => distance_le (gauge_two (unitary _))⟩

attribute [local instance] realModule
variable [CompactSpace X] [T2Space X] (B : Atlas X)

theorem twisted_length (m : ℕ) :
    quotientLength (Overlap.coordinates B).equiv.toLinearMap (Overlap.coordinates B).width
      (classOf hu _ (twisted ha m)) = Overlap.distanceSequence B (classOf hu a ha) m := by
  rw [show classOf hu _ (twisted ha m) = _ from class_power hu ha (-(m:ℤ)),
    neg_smul,quotient_neg,Nat.cast_smul_eq_nsmul]
  rfl

theorem lower_comparison :
    ∃ K : ℝ, 0 < K ∧ ∀ m, Overlap.distanceSequence B (classOf hu a ha) m ≤ K * error a m := by
  obtain ⟨K,hK,l⟩ := compare_distance B hu (Overlap.coordinates B).larger
  exact ⟨K,hK,fun m => (twisted_length hu ha B m).symm.trans_le (l _ (twisted ha m))⟩

variable [Finite I] (g : Good U)

include g in
theorem upper_comparison :
    ∃ K : ℝ, 0 < K ∧ ∀ m, error a m ≤ K * Overlap.distanceSequence B (classOf hu a ha) m := by
  obtain ⟨K,hK,l⟩ := upper hu g (Overlap.coordinates B).equiv (Overlap.coordinates B).larger
  exact ⟨K,hK,fun m => (l _ (twisted ha m)).trans_eq (congrArg (K * ·) (twisted_length hu ha B m))⟩

include hn g

theorem error_rate : Rate.alpha (error a) = Overlap.approximation B (classOf hu a ha) := by
  obtain ⟨C,hC,v⟩ := upper_comparison hu ha B g
  obtain ⟨D,hD,w⟩ := lower_comparison hu ha B
  exact (errors hu ha hn).equivalent (Overlap.sequence_data B hn) hC hD (fun m _ => v m)
    (fun m _ => w m)

theorem subsequence :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, 0 < k j) ∧
      Tendsto (Rate.root (error a) ∘ k) atTop (𝓝 (Overlap.approximation B (classOf hu a ha))) := by
  rw [← error_rate hu ha hn B g]
  exact (errors hu ha hn).subsequence

end ANNS.ChapterIII.FiberExpansion.Sharp


