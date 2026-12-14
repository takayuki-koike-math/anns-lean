module

public import ANNS.ChapterI.EllipticSmoothMatrixWeights
public import ANNS.ChapterI.EllipticWeakWindows

/-! # A local regularity criterion with smooth invertible matrix density

The given weak residual acts on tests in the second argument. The proof first controls the density-weighted coefficients and then inverts the density inside the test window.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {U K : Set (Chart n)} {M : Chart n → Fin r → Fin r → ℂ}

variable {F : Fin r → ℕ → Chart n → ℂ}

def weightedData (M : Chart n → Fin r → Fin r → ℂ) (F : Fin r → ℕ → Chart n → ℂ)
    (a : Fin r) (t : ℕ) (y : Chart n) : ℂ :=
  packMatrix r (M y) (fun b ↦ F b t y) a

theorem FrameWeight.action (hM : FrameWeight U M)
    (hs : ∀ a t,ContDiffOn ℝ ∞ (F a t) U) (a : Fin r) (t : ℕ) :
    ContDiffOn ℝ ∞ (weightedData M F a t) U := by
  change ContDiffOn ℝ ∞ (fun y ↦ ∑ b,M y a b * F b t y) U
  apply ContDiffOn.sum
  exact fun b _ ↦ (hM.smooth a b).mul (hs b t)

theorem FrameWeight.action_null (hM : FrameWeight U M) {σ : ℕ → ℂ}
    (hf : ∀ b,LocallyNull U (scaled σ (F b))) (a : Fin r) :
    LocallyNull U (scaled σ (weightedData M F a)) := by
  intro L hl hL
  have h (b : Fin r) := (hf b L hl hL).mul hL ((hM.smooth a b).continuousOn.mono hl)
  apply (Vanishes.sum Finset.univ h).congr
  intro t y _
  simp only [scaled,weightedData,packMatrix_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem testPair_scalar (d : ℂ) (f g : Chart n → ℂ) :
    testPair (fun y ↦ d * f y) g = conj d * testPair f g := by
  simp only [testPair,map_mul,mul_assoc,integral_const_mul]

theorem rapid_scaled (hr : RapidWeak U (adjointTerms A F)) {σ : ℕ → ℂ}
    (hs : Tendsto σ atTop (𝓝 0)) :
    RapidWeak U (adjointTerms A (fun a ↦ scaled σ (F a))) := by
  intro ψ ht p
  have hh := hs.star.mul (hr ψ ht p)
  rw [star_zero,zero_mul] at hh
  apply hh.congr'
  filter_upwards with t
  simp only [weakSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  have he : adjointTerms A (fun a ↦ scaled σ (F a)) a z t =
      fun y ↦ σ t * adjointTerms A F a z t y := by
    funext y
    exact mul_left_comm _ _ _
  rw [he,testPair_scalar]
  change conj (σ t) * _ = _
  exact mul_left_comm _ _ _

theorem weak_weighted_window (hU : IsOpen U) (hx : x ∈ U) (hm : 0 < m)
    (h : EllipticAt A x) (hA : ∀ z a b,ContDiffOn ℝ ∞ (fun y ↦ A z y a b) U)
    (hM : FrameWeight U M)
    (hs : ∀ a t,ContDiffOn ℝ ∞ (F a t) U)
    (hf : ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) → ∀ b,LocallyNull U (scaled σ (F b)))
    (hr : RapidWeak U (adjointTerms A (weightedData M F))) :
    ∃ W : Set (Chart n),IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ c : Chart n → ℂ,ContDiff ℝ ∞ c → HasCompactSupport c → tsupport c ⊆ W →
        ∀ a,ControlledDifferences (fun t y ↦ c y * F a t y) := by
  obtain ⟨W,ho,hx',hw,hq⟩ := weak_window hU hx hm h hA
  refine ⟨W,ho,hx',hw,?_⟩
  intro c hc hcs hcw a σ hσ w
  let d := fun b y ↦ c y * inverseEntry M a b y
  let G := fun b ↦ scaled σ (weightedData M F b)
  have hv (b : Fin r) : Vanishes univ (quotients w (fun t y ↦ d b y * G b t y)) := by
    obtain ⟨h₁,h₂⟩ := compact_multiplier hU hc hcs (hcw.trans hw) (hM.inverse_smooth hU a b)
    exact hq G (fun i t ↦ contDiffOn_const.mul (hM.action hs i t))
      (hM.action_null (hf σ hσ)) (rapid_scaled hr hσ) _ h₁ h₂
      (tsupport_mul_subset_left.trans hcw) b w
  have he : (fun t y ↦ σ t * (c y * F a t y)) =
      fun t y ↦ ∑ b,d b y * G b t y := by
    funext t y
    by_cases hy : y ∈ tsupport c
    · have he := hM.recover (fun b ↦ F b t y) (hw (hcw hy)) a
      change F a t y = ∑ b,inverseEntry M a b y * weightedData M F b t y at he
      rw [he,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      unfold d G scaled
      ring
    · simp [d,image_eq_zero_of_notMem_tsupport hy]
  rw [he,quotients_sum]
  exact Vanishes.sum Finset.univ hv

end ANNS.EllipticLocal
