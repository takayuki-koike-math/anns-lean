module

public import ANNSUedaBridge.FormalIVCompactLimits

/-! # ANNS IV.2.14. Adic and flatness rules for compacta -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false


open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

open ANNS.ChapterIV.SteinLimit.Compact Intrinsic
variable {R : LocRingSpC} {h : IsFormal R} {K L : Set R.space}

def KernelRule (k : SteinCompactum h K) : Prop :=
  defining R K = RingHom.ker (project h k.compact 0)

def NoetherianRule (R : LocRingSpC) (K : Set R.space) : Prop := IsNoetherianRing (B R K)

def CompleteRule (R : LocRingSpC) (K : Set R.space) : Prop :=
  IsAdicComplete (defining R K) (B R K)

def QuotientRule (k : SteinCompactum h K) : Prop :=
  ∀ n : ℕ, ∃ e : B R K ⧸ defining R K ^ (n+1) ≃+* Gamma R K n,
    ∀ s : B R K, e (Ideal.Quotient.mk _ s) = project h k.compact n s

def FlatCutRule (R : LocRingSpC) (K L : Set R.space) : Prop :=
  ∀ i : K ⊆ L, (cut (R := R) i).Flat

def FlatStalkRule (h : IsFormal R) (K : Set R.space) : Prop :=
  ∀ {x} (u : x ∈ interior K), (atPoint h u).Flat

theorem kernel_rule (k : SteinCompactum h K) : KernelRule k := k.kernel

theorem noetherian_rule (k : SteinCompactum h K) : NoetherianRule R K := k.noetherian

theorem complete_rule (k : SteinCompactum h K) : CompleteRule R K := k.adic.1

theorem quotient_rule (k : SteinCompactum h K) : QuotientRule k := k.adic.2

theorem cut_rule (k : SteinCompactum h K) (l : SteinCompactum h L) :
    FlatCutRule R K L := k.flat l

theorem flat_rule (k : SteinCompactum h K) : FlatStalkRule h K :=
  fun {_} t => Basis.germ_flat (inputs h) h k t

end ANNS.ChapterIV.SteinLimit
