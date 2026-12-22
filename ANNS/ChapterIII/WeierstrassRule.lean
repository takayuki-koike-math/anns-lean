module

public import ANNS.ChapterIII.WeierstrassInduction

/-! # Local analytic sign rules for a binary relation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def MatchSign (a b : ℝ) : Prop := (a < 0 ↔ b < 0) ∧ (a ≤ 0 ↔ b ≤ 0)

theorem MatchSign.zero {x y : ℝ} (h : MatchSign x y) : x = 0 ↔ y = 0 := by
  simp only [le_antisymm_iff]
  exact and_congr h.2 (not_lt.symm.trans ((not_congr h.1).trans not_lt))

/-- The pairwise condition can be forced near x by keeping finitely
many analytic signs fixed. -/
def Rule (x : E) (R : E → E → Prop) : Prop :=
  ∃ (J : Type) (_ : Finite J) (g : J → E → ℝ) (D : Set E),
    (∀ j, AnalyticAt ℝ (g j) x) ∧ D ∈ 𝓝 x ∧
      ∀ y ∈ D, ∀ z ∈ D, (∀ i, MatchSign (g i y) (g i z)) → R y z

namespace Rule
variable {x : E} {R S : E → E → Prop}

theorem trivialRule (h : ∀ y z, R y z) : Rule x R :=
  ⟨Unit,inferInstance,fun _ _ => 0,univ,fun _ => analyticAt_const,univ_mem,fun y _ z _ _ => h y z⟩

theorem sign {f : E → ℝ} (h : AnalyticAt ℝ f x) :
    Rule x (fun y z => MatchSign (f y) (f z)) :=
  ⟨Unit,inferInstance,fun _ => f,univ,fun _ => h,univ_mem,fun _ _ _ _ e => e ()⟩

theorem near (h : Rule x R) {D : Set E} (hd : D ∈ 𝓝 x)
    (hs : ∀ y ∈ D, ∀ z ∈ D, R y z → S y z) : Rule x S := by
  obtain ⟨J,t,g,A,hg,ha,he⟩ := h
  exact ⟨J,t,g,A ∩ D,hg,inter_mem ha hd,fun y hy z hz e =>
    hs y hy.2 z hz.2 (he y hy.1 z hz.1 e)⟩

theorem imp (h : Rule x R) (hs : ∀ y z, R y z → S y z) : Rule x S :=
  h.near univ_mem fun y _ z _ => hs y z

theorem all [Finite I] {P : I → E → E → Prop} (h : ∀ i, Rule x (P i)) :
    Rule x (fun y z => ∀ i, P i y z) := by
  choose J t g D a d e using h
  let _ := t
  exact ⟨Σ i, J i,inferInstance,fun p => g p.1 p.2,⋂ i, D i,fun _ => a _ _,
    iInter_mem.mpr d,fun y hy z hz he i => e i y (mem_iInter.mp hy i) z
      (mem_iInter.mp hz i) fun j => he ⟨i,j⟩⟩

theorem and (h : Rule x R) (g : Rule x S) : Rule x (fun y z => R y z ∧ S y z) := by
  let P := fun i : Bool => if i then R else S
  have hp : ∀ i, Rule x (P i) := by
    intro i
    cases i
    · exact g
    exact h
  exact (all hp).imp fun _ _ e => ⟨e true,e false⟩

theorem comp {P : F → F → Prop} {u : E → F} (hu : AnalyticAt ℝ u x)
    (h : Rule (u x) P) : Rule x (fun y z => P (u y) (u z)) := by
  obtain ⟨J,t,g,D,hg,hd,he⟩ := h
  exact ⟨J,t,fun i => g i ∘ u,u ⁻¹' D,fun i => (hg i).comp hu,
    hu.continuousAt.preimage_mem_nhds hd,fun _ hy _ hz => he _ hy _ hz⟩

end Rule

def CompactRules (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (K : Set E), IsCompact K → ∀ R : E → E → Prop, (∀ x ∈ K, Rule x R) →
    ∃ D : Set E, IsOpen D ∧ K ⊆ D ∧
      ∃ ι : Type, ∃ T : Triangulation D ι, ∀ {x y : D}, Shared T x y → R x.val y.val

theorem CompactRules.transfer (h : CompactRules E) (e : E ≃L[ℝ] F) : CompactRules F := by
  intro K hk R hr
  obtain ⟨D,ho,hs,ι,T,ht⟩ := h (e.symm '' K) (hk.image e.symm.continuous)
    (fun x y => R (e x) (e y)) (fun x hx => Rule.comp (e.analyticAt x) (hr _ (by
      obtain ⟨y,hy,rfl⟩ := hx
      rwa [e.apply_symm_apply])))
  let A := e.symm ⁻¹' D
  let j : ↥A ≃ₜ ↥D := e.symm.toHomeomorph.subtype fun _ => Iff.rfl
  refine ⟨A,ho.preimage e.symm.continuous,fun x hx => hs ⟨_,hx,rfl⟩,ι,along j T,?_⟩
  intro x y hxy
  have a : R (e (e.symm x.val)) (e (e.symm y.val)) := ht (x := j x) (y := j y) hxy
  rwa [e.apply_symm_apply,e.apply_symm_apply] at a

end ANNS.ChapterIII.Triangulations.WeierstrassLift
