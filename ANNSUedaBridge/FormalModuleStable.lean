module

public import ANNSUedaBridge.FormalModuleLevels
public import ANNSUedaBridge.FormalModuleApproximate
public import ANNSUedaBridge.FormalModuleSections

/-! # ANNS IV.2.19. Completion of an analytic finite quotient is just restriction to its support -/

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

namespace Powers
variable (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
include h hj hm

theorem local_representative (n : ℕ) (s : Vectors J (quotient J M n) U) (p : U) :
    ∃ (B : Opens R.space) (t : Coherence.Sec (quotient J M n) B),
      p.val.val ∈ B ∧ ∀ᶠ y in 𝓝 p.val, ∀ (i : y ∈ U) (b : y.val ∈ B),
        s.val ⟨y,i⟩ = AdicCompletion.of (J.atPoint y.val) _ (atGerm _ b t) := by
  obtain ⟨B,t,b,d⟩ := s.property p n
  refine ⟨B,t,b,?_⟩
  filter_upwards [d] with y k
  exact fun i u => collapse (killed h hj hm y.val n) (k i u)

/-- On an ambient open B the sections are exactly those of the analytic
quotient. In particular this identification also handles the empty
intersection with the support and does not require B to be Stein. -/
theorem stable (n : ℕ) (B : Opens R.space) :
    Bijective (expand J (quotient J M n) B) := by
  let Q := quotient J M n
  constructor
  · intro s t e
    apply sec_ext (M := Q)
    intro x b
    by_cases p : x ∈ J.support
    · exact (complete_bijective (killed h hj hm x n)).1
        (congrArg (fun u : Vectors J Q (J.pre B) => u.val ⟨⟨x,p⟩,b⟩) e)
    · exact (off_zero h hj hm n p _).trans (off_zero h hj hm n p _).symm
  intro s
  let P (x : R.space) (b : x ∈ B) (z : At Q x) :=
    ∀ p : x ∈ J.support, AdicCompletion.of (J.atPoint x) _ z = s.val ⟨⟨x,p⟩,b⟩
  have eq (x : R.space) (b : x ∈ B) (u v : At Q x) (e : P x b u) (g : P x b v) : u = v := by
    by_cases p : x ∈ J.support
    · exact (complete_bijective (killed h hj hm x n)).1 ((e p).trans (g p).symm)
    · exact (off_zero h hj hm n p u).trans (off_zero h hj hm n p v).symm
  have loc (x : B) : ∃ (W : Opens R.space) (i : W ≤ B), x.val ∈ W ∧
      ∃ t : Coherence.Sec Q W, ∀ y (w : y ∈ W), P y (i w) (atGerm Q w t) := by
    by_cases p : x.val ∈ J.support
    · let y : J.base := ⟨x.val,p⟩
      obtain ⟨A,t,a,e⟩ := local_representative h hj hm n s ⟨y,x.property⟩
      obtain ⟨L,l,w⟩ := ambient_near (J:=J) (y:=y) e
      let W := B ⊓ A ⊓ L
      let i : W ≤ B := inf_le_left.trans inf_le_left
      let j : W ≤ A := inf_le_left.trans inf_le_right
      refine ⟨W,i,⟨⟨x.property,a⟩,l⟩,Coherence.cut Q j t,?_⟩
      intro z r k
      rw [atGerm_cut]
      exact (w ⟨z,k⟩ r.2 (i r) (j r)).symm
    · let L : Opens R.space := ⟨J.supportᶜ,J.closed.isOpen_compl⟩
      exact ⟨B ⊓ L,inf_le_left,⟨x.property,p⟩,0,fun _ r k => (r.2 k).elim⟩
  obtain ⟨t,e⟩ := glue Q B P eq loc
  exact ⟨t,sections_ext fun p => e _ p.property p.val.property⟩
end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
