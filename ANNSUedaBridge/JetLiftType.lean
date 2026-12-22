module

public import ANNSUedaBridge.JetLiftSystem

/-! # ANNS IV.8.3. The line-bundle and defining-function tests for finite and infinite type. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K : Type} {Ω Ψ : Set X} {m n : ℕ}
variable {A : System C J Ω} {B : System C K Ψ}
namespace System

variable [T2Space X] (h : interior C = ∅)

theorem jet_of_attains (ho : A.Attains (n+1)) : (A.ueda h).JetTrivial C n := by
  obtain ⟨K,Ψ,B,ι,hm,hb⟩ := ho
  choose a ha hn he using fun i => Cartier.global_ratio A.toCover B.toCover (ι i) i h
  have hs : ∀ i, B.domain i ⊆ A.domain (ι i) ∩ B.domain i :=
    fun i _ hx => ⟨hm.sub i hx,hx⟩
  let L : Line.LiftCover A.domain C K := {
    V := B.domain
    isOpen := B.isOpen
    covers := B.covers
    ι := ι
    sub := hm.sub
    a := a
    hol i := (ha i).mono (hs i)
    ne i x hx := hn i x (hs i hx) }
  exact L.trivial ((A.glues_iff_order h L B (fun _ _ => Iff.rfl) hm.transition
    (fun i x hx => he i x (hs i hx))).mpr hb)

theorem hasOrder_of_jet (hj : (A.ueda h).JetTrivial C n) : HasOrder C (n+1) := by
  obtain ⟨L,hL⟩ := (Line.jetTrivial_iff_lifts A.covers).mp hj
  exact ⟨_,_,A.adjustedSystem L,A.adjusted_order L h hL⟩

variable (hs : Smooth C) (hc : IsCompact C) (ha : A.Order 1)
include hs hc ha

/-- The order μ = n+1 is attainable with the fixed comparison and first jet
if and only if the Ueda line has a global frame on the n-th thickening. -/
theorem lemma_8_3 (n : ℕ) : (A.ueda h).JetTrivial C n ↔ A.Attains (n+1) :=
  ⟨fun hj => (attains_iff hs hc ha (Nat.succ_pos n)).mpr (hasOrder_of_jet h hj),
    jet_of_attains h⟩

theorem jetTrivial_iff (n : ℕ) : (A.ueda h).JetTrivial C n ↔ HasOrder C (n+1) :=
  (lemma_8_3 h hs hc ha n).trans (attains_iff hs hc ha (Nat.succ_pos n))

theorem first_nontrivial (m : ℕ) :
    FiniteType C m ↔ 0 < m ∧ (∀ n < m,(A.ueda h).JetTrivial C n) ∧
      ¬ (A.ueda h).JetTrivial C m := by
  simp only [jetTrivial_iff h hs hc ha]
  refine ⟨fun hf => ⟨hf.1,fun _ hn => hf.2.1.mono hn,hf.2.2⟩,?_⟩
  rintro ⟨hp,ht,hf⟩
  cases m with
  | zero => exact False.elim (by omega)
  | succ m => exact ⟨hp,ht m (Nat.lt_succ_self m),hf⟩

theorem all_trivial :
    InfiniteType C ↔ ∀ n, (A.ueda h).JetTrivial C n :=
  forall_congr' fun n => (jetTrivial_iff h hs hc ha n).symm

end System

end
end ANNS.ChapterIV.SmoothCurve
