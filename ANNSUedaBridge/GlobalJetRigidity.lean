module

public import ANNSUedaBridge.GlobalJetLocal

/-! # ANNS IV.6.7. Rigidity on the compact reduced curve by the unitary norm principle. -/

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

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

variable (A : System C J Ω) (s : layer C n)
open scoped Classical

def chartCoeff (i : J) (x : X) : ℂ :=
  if hx : x ∈ C ∩ A.domain i then leading A ⟨x,hx.1⟩ i hx.2 s else 0

theorem chartCoeff_eq (i : J) (p : C) (hi : p.val ∈ A.domain i) :
    chartCoeff A s i p.val = leading A p i hi s :=
  dite_eq_left ⟨p.property,hi⟩

variable [T2Space X] (h : interior C = ∅) (hc : IsCompact C)
  (hr : ReducedAnalyticCurve C) (ha : A.Order 1)
include h hc hr ha

theorem locally (i : J) :
    IsLocallyConstant (fun x : ↥(C ∩ A.domain i) => chartCoeff A s i x.val) := by
  refine Normalization.compactReducedNormRigidity_proved C hr hc J A.domain A.isOpen A.covers
    (chartCoeff A s) ?_ ?_ i
  · intro j x hx
    obtain ⟨V,ho,hv,hs,a,hf,he⟩ := near A s ⟨x,hx.1⟩ j hx.2
    refine ⟨V,ho,hv,a,hf,?_⟩
    intro y hy
    have h1 := leading_value A ⟨y,hy.1.1⟩ j (hs hy.2) h s _ (he _ hy.2)
    rw [chartCoeff_eq A s j ⟨y,hy.1.1⟩ (hs hy.2)]
    exact h1.symm
  intro j k x hx hy
  let p : C := ⟨x,hx.1⟩
  rw [chartCoeff_eq A s j p hx.2,chartCoeff_eq A s k p hy.2,
    coeff_change A p j hx.2 h ha s k hy.2,norm_mul,norm_pow,
    A.unit_norm j k p.val ⟨hx.2,hy.2⟩,one_pow,one_mul]

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
