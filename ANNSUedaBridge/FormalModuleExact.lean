module

public import ANNSUedaBridge.FormalModuleExactAtMiddle
public import ANNSUedaBridge.FormalModuleSurjective

/-! # ANNS IV.2.19. Exactness of the completion functor on coherent analytic sheaves -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

theorem stein_inside (h : IsComplexSpace R) (J : DefiningIdeal R)
    (p : J.base) {W : Opens J.base} (a : p ∈ W) :
    ∃ B : Opens R.space, p.val ∈ B ∧ J.pre B ≤ W ∧
      Oka.Grauert.SteinOpen (ThickModel.functions h) B := by
  obtain ⟨A,rfl⟩ := J.pre_surjective W
  obtain ⟨B,i,b,s⟩ := ThickModel.atlas h p.val A a
  exact ⟨B,b,fun _ k => i k,s⟩

theorem epi (h : IsComplexSpace R) (hj : J.IsCoherent)
    (f : M ⟶ N) [Epi f] (hm : Coherent M) (hn : Coherent N) :
    Epi (morphism J f) := by
  apply Oka.Transfer.epi_of_lifts
  intro W t p a
  obtain ⟨B,b,i,u⟩ := stein_inside h J p a
  obtain ⟨s,v⟩ := onto h hj u f hm hn (restrict J N (homOfLE i) t)
  exact ⟨J.pre B,i,b,s,v⟩

/-- ANNS IV.2.19, first assertion (p.615). Exactness is in the abelian
category of sheaves of modules over the completed ring. -/
theorem shortExact (h : IsComplexSpace R) (hj : J.IsCoherent)
    {S : ShortComplex (Sh R)} (e : S.ShortExact)
    (h₁ : Coherent S.X₁) (h₂ : Coherent S.X₂) (h₃ : Coherent S.X₃) :
    (S.map (completion J)).ShortExact := by
  have := e.mono_f
  have := e.epi_g
  exact ShortComplex.ShortExact.mk' (exact h hj e h₁ h₂) (mono h J S.f h₂)
    (epi h hj S.g h₂ h₃)

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
