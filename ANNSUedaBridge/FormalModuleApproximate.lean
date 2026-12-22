module

public import ANNSUedaBridge.FormalModuleGlue
public import ANNSUedaBridge.FormalModulePredicate

/-! # ANNS IV.2.19. Analytic representatives of finite jets on one Stein open, uniformly in the order -/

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

theorem ambient_near {y : J.base} {P : J.base → Prop} (e : ∀ᶠ z in 𝓝 y, P z) :
    ∃ A : Opens R.space, y.val ∈ A ∧ ∀ z : J.base, z.val ∈ A → P z := by
  obtain ⟨S,t,o,b⟩ := eventually_nhds_iff.mp e
  let W : Opens J.base := ⟨S,o⟩
  obtain ⟨A,h⟩ := J.pre_surjective W
  have a : y ∈ J.pre A := h.symm ▸ (show y ∈ W from b)
  refine ⟨A,a,?_⟩
  intro z v
  exact t z (show z ∈ W from h ▸ (show z ∈ J.pre A from v))

/-- The n-th component of a completed section is an actual section of
the analytic quotient on the ambient open. It is zero off the support. -/
theorem finite_section (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (s : Vectors J M (J.pre B)) (n : ℕ) :
    ∃ t : Coherence.Sec (Powers.quotient J M n) B, ∀ (x : R.space) (b : x ∈ B)
      (p : x ∈ J.support),
      atGerm _ b t = Powers.equiv h hj hm n x
        (trunc (J.atPoint x) (At M x) n (s.val ⟨⟨x,p⟩,b⟩)) := by
  let Q := Powers.quotient J M n
  let P (x : R.space) (b : x ∈ B) (u : At Q x) :=
    ∀ p : x ∈ J.support, u = Powers.equiv h hj hm n x
      (trunc (J.atPoint x) (At M x) n (s.val ⟨⟨x,p⟩,b⟩))
  apply glue Q B P
  · intro x b u v e g
    by_cases p : x ∈ J.support
    · exact (e p).trans (g p).symm
    · exact (off_zero h hj hm n p u).trans (off_zero h hj hm n p v).symm
  intro x
  by_cases p : x.val ∈ J.support
  · let y : J.base := ⟨x.val,p⟩
    obtain ⟨A,t,a,e⟩ := s.property ⟨y,x.property⟩ n
    obtain ⟨L,l,w⟩ := ambient_near (J:=J) (y:=y) e
    let W := B ⊓ A ⊓ L
    let i : W ≤ B := inf_le_left.trans inf_le_left
    let j : W ≤ A := inf_le_left.trans inf_le_right
    refine ⟨W,i,⟨⟨x.property,a⟩,l⟩,
      Coherence.cut Q j ((Powers.proj J M n).val.app (op A) t),?_⟩
    intro z r k
    rw [atGerm_cut,w ⟨z,k⟩ r.2 (i r) (j r),Powers.equiv_mk,atGerm_map]
  · let L : Opens R.space := ⟨J.supportᶜ,J.closed.isOpen_compl⟩
    exact ⟨B ⊓ L,inf_le_left,⟨x.property,p⟩,0,fun _ r k => (r.2 k).elim⟩

/-- A common open B may be used for every order of a vector jet. -/
theorem approximate (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (u : Oka.Grauert.SteinOpen (ThickModel.functions h) B)
    (s : Vectors J M (J.pre B)) (n : ℕ) :
    ∃ t : Coherence.Sec M B, ∀ (x : R.space) (b : x ∈ B) (p : x ∈ J.support),
      trunc (J.atPoint x) (At M x) n (s.val ⟨⟨x,p⟩,b⟩) =
      reduce (J.atPoint x) (At M x) n (atGerm M b t) := by
  obtain ⟨v,e⟩ := finite_section h hj hm s n
  obtain ⟨t,rfl⟩ := OpenTower.lift_sections h u (Powers.short J M n)
    (Powers.coherent h hj hm n) v
  refine ⟨t,?_⟩
  intro x b p
  apply (Powers.equiv h hj hm n x).injective
  rw [← e x b p, Powers.equiv_mk,atGerm_map]

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
