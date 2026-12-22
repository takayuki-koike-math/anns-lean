module

public import ANNS.ChapterIII.PositiveTestPiece

/-! # ANNS III.2.103. Local expansion into positive constants with smooth nonnegative scalar factors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open Plurisubharmonic.Representation Set TopologicalSpace Filter
open scoped Manifold Topology ContDiff

variable {Ω : Opens (H n)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : H n → E} {ε : ℝ}

structure ScalarTests (Ω : Opens (H n)) (D : Set E) (P : (H n → E) → Prop) : Prop where
  zero : P 0
  add : ∀ {u v},P u → P v → P (u+v)
  constant : ∀ (φ : RTest Ω), (∀ z,0 ≤ φ z) → ∀ a ∈ D,P (fun z ↦ φ z • a)

variable {P : (H n → E) → Prop}

theorem ScalarTests.sum (h : ScalarTests Ω D P) {α : Type} [Fintype α]
    (u : α → H n → E) (hu : ∀ i,P (u i)) : P (∑ i,u i) := by
  suffices hh : ∀ s : Finset α,P (∑ i ∈ s,u i) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact h.add (hu i) ih

def Coordinates.bias (b : Coordinates D) := ∑ i,b.vec i

theorem Coordinates.step (b : Coordinates D) (F : H n → E) (ε : ℝ)
    {x y : H n} (hx : F x ∈ D) (hy : F y ∈ D) :
    F x + ∑ i,b.increment F ε x i y • b.vec i = F y + ε • b.bias := by
  simp only [increment,sub_smul,add_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    b.expansion _ hy,b.expansion _ hx,← Finset.smul_sum,bias]
  abel

theorem ScalarTests.bias (h : ScalarTests Ω D P) (b : Coordinates D)
    (φ : RTest Ω) (hφ : ∀ z,0 ≤ φ z) :
    P (fun z ↦ φ z • b.bias) := by
  have he : (fun z ↦ φ z • b.bias) = ∑ i,fun z ↦ φ z • b.vec i := by
    funext z
    rw [Coordinates.bias,Finset.smul_sum,Finset.sum_apply]
  rw [he]
  exact h.sum _ (fun i ↦ h.constant φ hφ _ (b.mem i))

theorem ScalarTests.piece (h : ScalarTests Ω D P) (b : Coordinates D)
    (hF : ContDiffOn ℝ ∞ F Ω) (hD : ∀ z ∈ Ω,F z ∈ D)
    (φ : RTest Ω) (hφ : ∀ z,0 ≤ φ z) (x : Ω)
    (hi : ∀ z,φ z ≠ 0 → ∀ i,0 ≤ b.increment F ε x.val i z) :
    P (fun z ↦ φ z • (F z + ε • b.bias)) := by
  let G (i : b.Index) (z : H n) := (φ z * b.increment F ε x.val i z) • b.vec i
  have hg (i) : P (G i) := by
    obtain ⟨ψ,hψ⟩ := test_piece φ _ (b.increment_smooth hF ε x.val i)
    have hn (z) : 0 ≤ ψ z := by
      rw [hψ]
      by_cases hz : φ z = 0
      · simp [hz]
      exact mul_nonneg (hφ z) (hi z hz i)
    have he : G i = (fun z ↦ ψ z • b.vec i) := by funext z; rw [hψ]
    rw [he]
    exact h.constant ψ hn _ (b.mem i)
  have hx := hD _ x.property
  have he : (fun z ↦ φ z • (F z + ε • b.bias)) =
      (fun z ↦ φ z • F x.val) + ∑ i,G i := by
    funext z
    rw [Pi.add_apply,Finset.sum_apply]
    by_cases hz : φ z = 0
    · simp [G,hz]
    have hy := hD _ (φ.tsupport_subset (subset_tsupport φ hz))
    rw [← b.step F ε hx hy,smul_add,Finset.smul_sum]
    simp only [G,mul_smul]
  rw [he]
  exact h.add (h.constant φ hφ _ hx) (h.sum G hg)

end ANNS.ChapterIII.Bidegree.Frame
