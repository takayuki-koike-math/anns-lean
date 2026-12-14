module

public import ANNS.ChapterI.EllipticBesselOperator

/-! # Realization of scalar differential expressions and their principal parts

Keep the order bound and the principal symbol together. The output uses the original canonical multi-index convention.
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

variable {U : Set (Chart n)}
    {T T' : (Chart n → ℂ) → Chart n → ℂ} {S S' : Chart n → Chart n → ℂ}


def topWord (m : ℕ) (w : List (Fin n)) (ξ : Chart n) : ℂ :=
  if w.length = m then (w.map (realCovector ξ)).prod else 0

def Expression (U : Set (Chart n)) (m : ℕ)
    (T : (Chart n → ℂ) → Chart n → ℂ) (S : Chart n → Chart n → ℂ) : Prop :=
  ∃ c : JetIndex n m → Chart n → ℂ,(∀ z,ContDiffOn ℝ ∞ (c z) U) ∧
    (∀ f,ContDiff ℝ ∞ f → ∀ x ∈ U,T f x =
      ∑ z,c z x * diff (canonicalWord z.2) f x) ∧
    (∀ x ∈ U,∀ ξ,S x ξ = ∑ z,c z x * topWord m (canonicalWord z.2) ξ)

theorem Expression.congr (h : Expression U m T S)
    (ht : ∀ f, ContDiff ℝ ∞ f → EqOn (T f) (T' f) U)
    (hs : ∀ x ∈ U,∀ ξ,S x ξ = S' x ξ) : Expression U m T' S' := by
  obtain ⟨c,hc,he,hp⟩ := h
  exact ⟨c,hc,fun f hf x hx ↦ (ht f hf hx).symm.trans (he f hf x hx),
    fun x hx ξ ↦ (hs x hx ξ).symm.trans (hp x hx ξ)⟩

theorem Expression.atom (hU : IsOpen U) (w : List (Fin n)) (hw : w.length ≤ m)
    {a : Chart n → ℂ} (ha : ContDiffOn ℝ ∞ a U) :
    Expression U m (fun f x ↦ a x * diff w f x) (fun x ξ ↦ a x * topWord m w ξ) := by
  classical
  obtain ⟨α,hα⟩ := index_of_word w rfl
  let j : JetIndex n m := ⟨⟨w.length,by omega⟩,α⟩
  refine ⟨fun z ↦ if z = j then a else 0,fun z ↦ ?_,?_,?_⟩
  · dsimp only
    split
    · exact ha
    · exact contDiffOn_const
  · intro f hf x hx
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      exact congrArg (a x * ·) (diff_index hU hf.contDiffOn hα hx)
    · intro z _ hz
      simp [hz]
    · simp
  · intro x _ ξ
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      change _ = a x * topWord m (canonicalWord α) ξ
      rw [topWord,topWord,← hα.length_eq,(hα.map (realCovector ξ)).prod_eq]
    · intro z _ hz
      simp [hz]
    · simp

theorem Expression.add (h : Expression U m T S) (h' : Expression U m T' S') :
    Expression U m (fun f x ↦ T f x + T' f x) (fun x ξ ↦ S x ξ + S' x ξ) := by
  obtain ⟨c,hc,he,hp⟩ := h
  obtain ⟨d,hd,hf,hq⟩ := h'
  refine ⟨fun z x ↦ c z x + d z x,fun z ↦ (hc z).add (hd z),?_,?_⟩
  · intro f hg x hx
    simp only [he f hg x hx,hf f hg x hx,add_mul,Finset.sum_add_distrib]
  · intro x hx ξ
    simp only [hp x hx ξ,hq x hx ξ,add_mul,Finset.sum_add_distrib]

theorem Expression.mul (h : Expression U m T S) {a : Chart n → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) :
    Expression U m (fun f x ↦ a x * T f x) (fun x ξ ↦ a x * S x ξ) := by
  obtain ⟨c,hc,he,hp⟩ := h
  refine ⟨fun z x ↦ a x * c z x,fun z ↦ ha.mul (hc z),?_,?_⟩
  · intro f hg x hx
    simp only [he f hg x hx,Finset.mul_sum,mul_assoc]
  · intro x hx ξ
    simp only [hp x hx ξ,Finset.mul_sum,mul_assoc]

theorem Expression.sum {ι : Type*} (s : Finset ι)
    {F : ι → (Chart n → ℂ) → Chart n → ℂ} {G : ι → Chart n → Chart n → ℂ}
    (h : ∀ i,Expression U m (F i) (G i)) :
    Expression U m (fun f x ↦ ∑ i ∈ s,F i f x) (fun x ξ ↦ ∑ i ∈ s,G i x ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ ↦ 0,fun _ ↦ contDiffOn_const,?_,?_⟩ <;> simp
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

end ANNS.EllipticLocal
