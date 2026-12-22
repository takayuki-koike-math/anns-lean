module

public import ANNSUedaBridge.FormalTensorSource
public import ANNSUedaBridge.FormalTensorSyzygies

/-! # ANNS IV.2.19. The comparison from the pullback of modules is bijective on every stalk -/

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

/-- Vanishing of a relation obtained by extension of scalars. -/
theorem extend_zero {S T : Type} [CommRing S] [CommRing T]
    {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module S P] [Module T Q]
    {ρ : S →+* T} (f : P →ₛₗ[ρ] Q)
    {I K : Type} [Fintype I] [Fintype K] (s : I → P) (r : K → I → S)
    (v : K → T) (a : I → T) (z : ∀ k, (∑ i, r k i • s i) = 0)
    (e : ∀ i, (∑ k, v k * ρ (r k i)) = a i) :
    (∑ i, a i • f (s i)) = 0 := by
  simp only [← e,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  simp only [mul_smul,← map_smulₛₗ,← Finset.smul_sum,← map_sum,z,map_zero,smul_zero]

theorem tensor_bijective (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (p : J.base) :
    Bijective (atMap (R:=object J) (tensorHom J M) p) := by
  let f := atMap (R:=object J) (tensorHom J M) p
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro z e
    obtain ⟨I,t,a,s,rfl⟩ := pulled_span J p M z
    rw [map_sum] at e
    have d : (∑ i, a i • expanded J M p (s i)) = 0 :=
      (Finset.sum_congr rfl (fun i _ => (map_smul f (a i) (pulled J M p (s i))).symm)).trans e
    obtain ⟨K,l,r,v,b,c⟩ := Division.syzygies h hj hm p s a d
    exact extend_zero (pulled J M p) s r v a b c
  · intro z
    obtain ⟨I,t,a,s,rfl⟩ := Division.expanded_span h hj hm p z
    refine ⟨∑ i, a i • pulled J M p (s i),?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul f (a i) (pulled J M p (s i))

theorem tensor_isIso (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    IsIso (tensorHom J M) :=
  (SheafModules.isIso_iff_bijective_stalkMap
    (O:=ComplexGeometry.structureSheaf (object J)) (tensorHom J M)).mpr (tensor_bijective h hj hm)


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
