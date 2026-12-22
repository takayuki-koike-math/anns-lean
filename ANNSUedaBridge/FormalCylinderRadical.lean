module

public import ANNSUedaBridge.FormalCylinderFiber

/-! # ANNS IV.2.10. The equations of the zero section are radical -/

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

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

theorem equal_by_stalks {R : LocRingSpC} {J K : DefiningIdeal R}
    (h : ∀ x : R.space, J.atPoint x = K.atPoint x) : J = K := by
  have g : J.sub = K.sub := by
    apply SheafOfModules.Submodule.ext
    apply PresheafOfModules.Submodule.ext
    intro A
    apply Submodule.ext
    intro s
    change s ∈ J.onOpen A.unop ↔ s ∈ K.onOpen A.unop
    rw [J.onOpen_iff,K.onOpen_iff]
    exact forall_congr' fun z => by rw [h]
  exact congrArg (fun m => DefiningIdeal.mk (R:=R) m) g

theorem normal_radical (d r : ℕ) : (normal d r).IsRadical := by
  change (Ideal.span (range (coord d r))).IsRadical
  rw [← normal_kernel]
  exact RingHom.ker_isPrime _ |>.isRadical

theorem radical_on (p : Center U r) : ((equations U r).atPoint p.val).IsRadical := by
  have t (a : LocalRing (ambient U r) p.val) :
      a ∈ (equations U r).atPoint p.val ↔ localChart p.val a ∈ normal d r := by
    have h := (dense p).orders 1 a
    rw [pow_one,pow_one] at h
    exact h
  intro a ha
  obtain ⟨n,hn⟩ := ha
  apply (t a).mpr
  apply normal_radical d r
  exact ⟨n,(map_pow (localChart p.val) a n) ▸ (t _).mp hn⟩

theorem radical (p : tube U r) : ((equations U r).atPoint p).IsRadical := by
  by_cases h : p ∈ (equations U r).support
  · exact radical_on ⟨p,h⟩
  · have e : (equations U r).atPoint p = ⊤ := not_ne_iff.mp h
    rw [e]
    exact fun _ _ => Submodule.mem_top

theorem reduced (U : Opens (E d)) (r : ℕ) :
    FormalSpace.reducedIdeal (equations U r) = equations U r := by
  apply equal_by_stalks
  intro x
  rw [FormalSpace.reduced_at (complex U r) (coherent U r),(radical x).radical]

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
