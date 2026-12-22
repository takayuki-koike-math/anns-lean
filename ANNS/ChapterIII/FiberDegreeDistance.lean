module

public import ANNS.ChapterIII.FiberCompactCover
public import ANNS.ChapterIII.UedaQuotientMetric
public import ANNS.ChapterIII.UedaEuclidean

/-! # ANNS III.2.206. The positive distances in (242) and the signed tensor powers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {d R : ℝ} {c : Class X Torus}

def distances (φ : Class X ℝ →ₗ[ℝ] E) (d : ℝ) (c : Class X Torus) (k : ℕ) : ℝ :=
  quotientLength φ d (k • c)

theorem distance_signed (φ : Class X ℝ →ₗ[ℝ] E) (d : ℝ) (c : Class X Torus) (n : ℤ) :
    quotientLength φ d (n • c) = distances φ d c n.natAbs := by
  cases n with
  | ofNat j =>
    change quotientLength φ d ((j:ℤ) • c) = quotientLength φ d (j • c)
    rw [Nat.cast_smul_eq_nsmul]
  | negSucc j =>
    change quotientLength φ d (-(↑(j+1:ℕ):ℤ) • c) = quotientLength φ d ((j+1) • c)
    rw [neg_smul,quotient_neg,Nat.cast_smul_eq_nsmul]

theorem distances_zero (φ : Class X ℝ →ₗ[ℝ] E) (d : ℝ) (c : Class X Torus) :
    distances φ d c 0 = 0 := by rw [distances,zero_smul,quotient_zero]

theorem distances_bound (hd : Larger φ d) (c : Class X Torus) (k : ℕ) :
    0 ≤ distances φ d c k ∧ distances φ d c k ≤ d :=
  ⟨quotient_nonneg hd _,hd.bound _⟩

theorem distances_pos [CompactSpace X] [T2Space X] (B : Atlas X)
    (e : Class X ℝ ≃ₗ[ℝ] E) (hd : Larger e.toLinearMap d)
    (hn : ¬ IsOfFinAddOrder c) (k : ℕ) (hk : 0 < k) :
    0 < distances e.toLinearMap d c k := by
  apply lt_of_le_of_ne (distances_bound hd c k).1
  intro he
  have p := (quotient_zero_iff B e hd (k • c)).mp he.symm
  have j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr p
  rw [addOrderOf_eq_zero_iff.mpr hn,zero_dvd_iff] at j
  exact hk.ne' j

namespace Shrink

variable (Q : Shrink U)

def twisted (a : Edges U Torus) (n : ℤ) : Edges Q.patch Torus :=
  (-n) • OrderedCech.pull (GX X Torus).obj Q.toCover 1 a

theorem closed (ha : Closed a) (n : ℤ) : Closed (Q.twisted a n) :=
  closed_power (refine_closed Q.toCover ha) _

theorem factor (a : Edges U Torus) (n : ℤ) (i j : Q.Index) (x : X)
    (hi : x ∈ Q.patch i) (hj : x ∈ Q.patch j) :
    transition (Q.twisted a n) i j x = transition a (Q.tag i) (Q.tag j) x ^ (-n) := by
  rw [twisted,transition_power,transition,refine_value _ _ _ _ _ hi hj]
  rfl

theorem length (hu : iSup U = ⊤) (ha : Closed a) (n : ℤ)
    (φ : Class X ℝ →ₗ[ℝ] E) (d : ℝ) :
    quotientLength φ d (classOf Q.total (Q.twisted a n) (Q.closed ha n)) =
      distances φ d (classOf hu a ha) n.natAbs := by
  have h := class_power Q.total (refine_closed Q.toCover ha) (-n)
  rw [refine_class Q.toCover hu Q.total a ha] at h
  refine (congrArg (quotientLength φ d) h).trans ?_
  rw [neg_smul,quotient_neg,distance_signed]

end Shrink

end ANNS.ChapterIII.FiberExpansion.Overlap

