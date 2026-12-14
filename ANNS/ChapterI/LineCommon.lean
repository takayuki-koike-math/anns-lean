module

public import ANNS.ChapterI.LineTotal

/-! # Local logarithms on the common refinement of two unrelated atlases
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CategoryTheory Integral Integral.CechSimplicial ANNS.SmallSingular
open scoped Simplicial
universe u
variable {X κ ι : Type u} [TopologicalSpace X] {W : κ → Set X} {U : ι → Set X}
open CousinData
variable {τ : Type u} {P : Good X ι} {Q : Good X τ}

theorem local_log {V : Set X} (hV : IsOpen V) {g : X → ℂˣ}
    (hg : ContinuousOn g V) (x : X) (hx : x ∈ V) :
    ∃ (W : Set X) (D : X → ℂ),IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ ContinuousOn D W ∧
      ∀ y ∈ W,Exp (D y) = g y := by
  obtain ⟨b,hb⟩ := exp_surjective (g x)
  obtain ⟨e,he,ec⟩ := cov.isLocalHomeomorph (b * period)
  let f := nz ∘ g
  have hf := continuous_nz.comp_continuousOn hg
  have h : f x ∈ e.target := by
    change nz (g x) ∈ e.target
    rw [← hb,← cover_period,ec]
    exact e.map_source he
  let W := V ∩ f ⁻¹' e.target
  have hw : IsOpen W := hf.isOpen_inter_preimage hV e.open_target
  refine ⟨W,fun y ↦ (e.symm (f y)) / period,hw,⟨hx,h⟩,inter_subset_left,
    (e.continuousOn_symm.comp (hf.mono inter_subset_left) (fun _ hy ↦ hy.2)).div_const _,?_⟩
  intro y hy
  apply Units.ext
  change Complex.exp (_ / period * period) = _
  rw [div_mul_cancel₀ _ period_ne]
  have hr : cover (e.symm (f y)) = f y := by rw [ec];exact e.right_inv hy.2
  exact congrArg Subtype.val hr

theorem change_logs {a : Data P} {b : Data Q} (h : a.ordinary = b.ordinary) :
    ∃ (V : X → Set X) (l : Refine V P.U) (r : Refine V Q.U) (D : X → X → ℂ),
      (∀ i,IsOpen (V i)) ∧ (∀ x,∃ i,x ∈ V i) ∧ (∀ i,ContinuousOn (D i) (V i)) ∧
      ∀ i j x,x ∈ V i → x ∈ V j →
        Exp (D i x) * a.z (l.f i) (l.f j) x = b.z (r.f i) (r.f j) x * Exp (D j x) := by
  obtain ⟨C,hC⟩ := (show GaugeRelated a.cocycle b.cocycle from Quotient.exact h)
  let k := fun x ↦ (C.cover x).choose
  choose V D op mem le hc he using fun x ↦
    local_log (C.opened (k x)) (C.cont (k x)) x (C.cover x).choose_spec
  refine ⟨V,⟨C.l ∘ k,fun i ↦ (le i).trans (C.left _)⟩,⟨C.r ∘ k,fun i ↦ (le i).trans (C.right _)⟩,
    D,op,fun x ↦ ⟨x,mem x⟩,hc,?_⟩
  intro i j x hi hj
  rw [he i _ hi,he j _ hj]
  exact C.compatible_iff.mp hC _ _ x (le i hi) (le j hj)

structure Difference (l : Refine W P.U) (r : Refine W Q.U)
    (n : Cycles P) (n' : Cycles Q) where
  M : κ → κ → X → ℂ
  cont : ∀ i j,ContinuousOn (M i j) (W i ∩ W j)
  period_one : ∀ i j x,x ∈ W i → x ∈ W j → Exp (M i j x) = 1
  delta : ∀ i j k x,x ∈ W i → x ∈ W j → x ∈ W k →
    M j k x - M i k x + M i j x = (tripleAt n.val (l.f i) (l.f j) (l.f k) : ℂ)
      - tripleAt n'.val (r.f i) (r.f j) (r.f k)

theorem common {a : Data P} {b : Data Q} {n : Cycles P} {n' : Cycles Q}
    (ha : Rep a n) (hb : Rep b n') (h : a.ordinary = b.ordinary) :
    ∃ (V : X → Set X) (l : Refine V P.U) (r : Refine V Q.U),
      (∀ i,IsOpen (V i)) ∧ (∀ x,∃ i,x ∈ V i) ∧ Nonempty (Difference l r n n') := by
  obtain ⟨L,hL,eL,rL⟩ := ha
  obtain ⟨N,hN,eN,rN⟩ := hb
  obtain ⟨V,l,r,D,ho,hv,hD,eD⟩ := change_logs h
  refine ⟨V,l,r,ho,hv,⟨⟨fun i j x ↦ D i x + L (l.f i) (l.f j) x -
    (N (r.f i) (r.f j) x + D j x),?_,?_,?_⟩⟩⟩
  · intro i j
    exact (((hD i).mono inter_subset_left).add ((hL _ _).mono
      (inter_subset_inter (l.le i) (l.le j)))).sub
      (((hN _ _).mono (inter_subset_inter (r.le i) (r.le j))).add ((hD j).mono inter_subset_right))
  · intro i j x hi hj
    rw [exp_sub,exp_add,exp_add,eL _ _ x (l.le _ hi) (l.le _ hj),
      eN _ _ x (r.le _ hi) (r.le _ hj),div_eq_one,eD i j x hi hj]
  · intro i j k x hi hj hk
    rw [← rL _ _ _ x (l.le _ hi) (l.le _ hj) (l.le _ hk),
      ← rN _ _ _ x (r.le _ hi) (r.le _ hj) (r.le _ hk)]
    abel

end ANNS.LineClass
