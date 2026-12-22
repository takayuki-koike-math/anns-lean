module

public import ANNSUedaBridge.JetClasses
public import ANNSUeda.Theorem813

/-! # ANNS IV.8.4–5. The defining-system classification and independence of presentations. -/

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
  (hs : Smooth C) (hc : IsCompact C) (ha : A.Order 1)
include hs hc ha

theorem formal_iff_infinite : (A.ueda h).formalClass A.covers = 1 ↔ InfiniteType C :=
  (formal_iff_attains (hs.reduced hc.isClosed) hc h ha).trans (infinite_iff hs hc ha)

theorem alpha_iff : A.Alpha h ↔ ∃ m, FiniteType C m :=
  (formal_iff_infinite h hs hc ha).not.trans (finite_iff ⟨_,_,A,ha⟩).symm

theorem beta_iff : A.Beta h ↔ A.Linearizes :=
  ueda_trivial_iff hs hc ha h

theorem gamma_iff : A.Gamma h ↔ InfiniteType C ∧ ¬ A.Linearizes :=
  and_congr (formal_iff_infinite h hs hc ha) (beta_iff h hs hc ha).not

theorem remark_8_5 : (A.Alpha h ↔ ∃ m, FiniteType C m) ∧
    (A.Beta h ↔ A.Linearizes) ∧ (A.Gamma h ↔ InfiniteType C ∧ ¬ A.Linearizes) :=
  ⟨alpha_iff h hs hc ha,beta_iff h hs hc ha,gamma_iff h hs hc ha⟩

theorem invariant_classes (hb : B.Order 1) :
    (A.Alpha h ↔ B.Alpha h) ∧ (A.Beta h ↔ B.Beta h) ∧ (A.Gamma h ↔ B.Gamma h) := by
  have e := (linearizes_iff hs hc ha).trans (linearizes_iff hs hc hb).symm
  rw [alpha_iff h hs hc ha,alpha_iff h hs hc hb,beta_iff h hs hc ha,
    beta_iff h hs hc hb,gamma_iff h hs hc ha,gamma_iff h hs hc hb,e]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem infinite_iff_beta_of_fplb (hf : Line.FPLB C) :
    InfiniteType C ↔ A.Beta h :=
  ⟨fun hi => hf _ _ ((formal_iff_infinite h hs hc ha).mpr hi),
    fun hb => ((beta_iff h hs hc ha).mp hb).infinite.infiniteType⟩

theorem no_gamma (hk : _root_.IsConnected C) (ht : Criterion hs hc ha) : ¬ A.Gamma h := by
  rintro hg
  obtain ⟨hi,hl⟩ := (gamma_iff h hs hc ha).mp hg
  exact hl ((theorem_8_13_iff hs hc hk ha ht).1.mp hi)

end System

end
end ANNS.ChapterIV.SmoothCurve
