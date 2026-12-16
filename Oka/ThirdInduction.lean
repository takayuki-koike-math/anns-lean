module

public import Oka.PatchDenominator

/-! Noetherian induction without a purity hypothesis. A prescribed analytic set absorbs the redundant components. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {S T A B Z X : Set V} {a : V} {f : V → ℂ}

/-- Keep the parts of Z needed outside X. The retained set A has a coherent
dense part S disjoint from X. All inclusions are inclusions of germs. -/
def Resolve (Z X : Set V) (a : V) : Prop :=
  ∃ S A, Piece S A a ∧ (∀ᶠ z in 𝓝 a, z ∈ A → z ∈ Z) ∧
    (∀ᶠ z in 𝓝 a, z ∈ Z → z ∈ A ∪ X) ∧ Separates S X a

theorem resolve_empty (h : ∀ᶠ z in 𝓝 a, z ∈ Z → z ∈ X) : Resolve Z X a :=
  ⟨_,_,Piece.empty a,by simp,by simpa using h,Separates.empty _ _⟩

theorem resolve_union (he : ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ A ∪ B)
    (h : Resolve A (X ∪ B) a)
    (k : ∀ T, AnalyticSetAt T a → Resolve B (X ∪ T) a) : Resolve Z X a := by
  obtain ⟨S,U,P,hu,ha,hs⟩ := h
  obtain ⟨T,W,Q,hw,hb,ht⟩ := k U P.space
  have hS : ∀ᶠ z in 𝓝 a, z ∈ S → z ∉ W := by
    filter_upwards [hs.off,hw] with z hz hzw h' h'' using hz h' (Or.inr (hzw h''))
  have hT : ∀ᶠ z in 𝓝 a, z ∈ T → z ∉ U :=
    ht.off.mono fun _ hz h' h'' => hz h' (Or.inr h'')
  refine ⟨_,_,P.union Q hS hT,?_,?_,?_⟩
  · filter_upwards [he,hu,hw] with z hz hu' hw' h'
    exact hz.mpr (Or.imp hu' hw' h')
  · filter_upwards [he,ha,hb] with z hz ha' hb' h'
    simp only [mem_union] at *
    tauto
  · apply hs.union ht (P.dense.sub.mono fun _ hz h' => (hz h').1)
    filter_upwards [Q.dense.sub,hw] with z hz hz' ht' using hz' (hz ht').1

theorem strict_cut {hf : AnalyticAt ℂ f a} (hn : germAt f a hf ∉ ideal Z a) :
    ideal Z a < ideal {z | z ∈ Z ∧ f z = 0} a := by
  refine lt_of_le_not_ge (ideal_anti (Eventually.of_forall fun _ hz => hz.1)) ?_
  exact fun h => hn (h ((mem_ideal hf).mpr (Eventually.of_forall fun _ hz => hz.2)))

theorem split_nonprime (hZ : AnalyticSetAt Z a) (ha : a ∈ Z) (hp : ¬ (ideal Z a).IsPrime) :
    ∃ A B : Set V, AnalyticSetAt A a ∧ AnalyticSetAt B a ∧
      ideal Z a < ideal A a ∧ ideal Z a < ideal B a ∧
      ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ A ∪ B := by
  have hne : ideal Z a ≠ ⊤ := by
    intro he
    have h1 : germAt (fun _ : V => (1 : ℂ)) a analyticAt_const ∈ ideal Z a := by rw [he]; trivial
    exact one_ne_zero ((mem_ideal _).mp h1 |>.self_of_nhds ha)
  rw [Ideal.isPrime_iff, and_iff_right hne] at hp
  push Not at hp
  obtain ⟨u,v,huv,hu,hv⟩ := hp
  obtain ⟨g,hg,rfl⟩ := exists_germAt_representative u a
  obtain ⟨k,hk,rfl⟩ := exists_germAt_representative v a
  refine ⟨_,_,hZ.cut hg,hZ.cut hk,strict_cut hu,strict_cut hv,?_⟩
  filter_upwards [(mem_ideal (Z := Z) (hg.mul hk)).mp huv] with z hz
  exact ⟨fun h => (mul_eq_zero.mp (hz h)).imp (And.intro h) (And.intro h),
    fun h => h.elim And.left And.left⟩

variable [FiniteDimensional ℂ V]

theorem resolve_prime (hZ : AnalyticSetAt Z a) (ha : a ∈ Z) (hp : (ideal Z a).IsPrime)
    (hX : AnalyticSetAt X a) : Resolve Z X a := by
  by_cases h : ideal X a ≤ ideal Z a
  · exact resolve_empty (ideal_sub hX h)
  obtain ⟨u,hu,hn⟩ := Set.not_subset.mp (show ¬(ideal X a : Set (HolGerm V)) ⊆ ideal Z a from h)
  obtain ⟨g,hg,rfl⟩ := exists_germAt_representative u a
  obtain ⟨S,hs,hc,⟨b,hb⟩,he⟩ := prime_patch hZ ha hp hg hn
  refine ⟨S,Z,⟨hZ,hs,hc⟩,by simp,Eventually.of_forall (fun _ => Or.inl),?_⟩
  exact hb.separate hg ((mem_ideal hg).mp hu) he

theorem resolve (hZ : AnalyticSetAt Z a) (hX : AnalyticSetAt X a) : Resolve Z X a := by
  have hno := HolGerm.noetherian V
  have hw : WellFounded ((· > ·) : Ideal (HolGerm V) → Ideal (HolGerm V) → Prop) :=
    IsNoetherian.wf hno
  generalize hI : ideal Z a = I
  induction I using hw.induction generalizing Z X with
  | h I ih =>
    subst I
    by_cases ha : a ∈ Z
    · by_cases hp : (ideal Z a).IsPrime
      · exact resolve_prime hZ ha hp hX
      obtain ⟨A,B,hA,hB,ha',hb',he⟩ := split_nonprime hZ ha hp
      exact resolve_union he (ih _ ha' hA (image_union hX hB) rfl)
        (fun _ hT => ih _ hb' hB (image_union hX hT) rfl)
    · exact resolve_empty ((analytic_away hZ ha).mono fun _ hz h' => (hz h').elim)

theorem dense_patch (hZ : AnalyticSetAt Z a) :
    ∃ S, DensePart S Z a ∧ CoherentAt S a ∧ ∃ b, Clears S a b := by
  obtain ⟨S,A,H,hs,hz,b,hb,_⟩ := resolve hZ (analytic_empty a)
  have he : ∀ᶠ z in 𝓝 a, z ∈ A ↔ z ∈ Z := by
    filter_upwards [hs,hz] with z hs' hz' using ⟨hs',by simpa using hz'⟩
  exact ⟨S,H.dense.congr he,H.coherent,b,hb⟩

/-- Oka III in arbitrary finite dimension. Every weak germ on the regular
locus, including at singular centres, has locally uniform finite generation
and the relations of every finite system are locally finitely generated. -/
theorem okaIII (hZ : AnalyticSetAt Z a) : CoherentAt (smooth Z) a := by
  obtain ⟨_,h,hc,_⟩ := dense_patch hZ
  exact h.transfer hc

end Oka.Third
