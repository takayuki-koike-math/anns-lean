module

public import Oka.CoordinateProjection

/-! Coordinate germs and the identities for setting any sublist of coordinates to zero. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Oka Oka.HolGerm Oka.Cartan RingTheory.Sequence
variable {I : Type} [Fintype I] {i j : I} {l : List I}

def variableAt (i : I) : GermRing I := ofFun (fun z : Space I => z i) (analytic_coord i 0)

theorem repr (a : GermRing I) :
    ∃ (f : Space I → ℂ) (hf : AnalyticAt ℂ f 0), ofFun f hf = a :=
  ⟨a.representative,a.representative_analytic,Subtype.ext a.representative_germ⟩

theorem variable_ne_zero (i : I) : variableAt i ≠ 0 := by
  intro e
  have h : ∀ᶠ z in 𝓝 (0 : Space I), z i = 0 := Germ.coe_eq.mp (congrArg Subtype.val e)
  let v : Space I := Pi.single i 1
  have t : Tendsto (fun s : ℂ => s • v) (𝓝[≠] 0) (𝓝 0) := by
    have k : Continuous (fun s : ℂ => s • v) := continuous_id.smul continuous_const
    simpa only [ContinuousWithinAt,zero_smul] using
      (k.continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ))
  have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨s,hs,e⟩ := (hn.and (t.eventually h)).exists
  exact hs (show s = 0 by simpa [v] using e)

theorem evaluate_variable (l : List I) (i : I) :
    evaluate l (variableAt i) = if i ∈ l then 0 else variableAt i := by
  split
  · next h =>
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun z =>
      show project l z i = 0 by simp [project,h])
  · next h =>
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun z =>
      show project l z i = z i by simp [project,h])

theorem evaluate_nil (a : GermRing I) : evaluate [] a = a := by
  obtain ⟨f,hf,rfl⟩ := repr a
  apply Subtype.ext
  exact Germ.coe_eq.mpr (Eventually.of_forall fun z =>
    show f (project [] z) = f z by simp [show project [] z = z by ext; simp [project]])

theorem evaluate_cons (i : I) (l : List I) (a : GermRing I) :
    evaluate l (evaluate [i] a) = evaluate (i :: l) a := by
  obtain ⟨f,hf,rfl⟩ := repr a
  apply Subtype.ext
  exact Germ.coe_eq.mpr (Eventually.of_forall fun z =>
    congrArg f (project_cons i l z))

theorem evaluate_all (h : ∀ i, i ∈ l) (a : GermRing I) :
    evaluate l a = 0 ↔ HolGerm.value a = 0 := by
  obtain ⟨f,hf,rfl⟩ := repr a
  constructor
  · intro he
    have e : ∀ᶠ z in 𝓝 (0 : Space I), f (project l z) = 0 :=
      Germ.coe_eq.mp (congrArg Subtype.val he)
    rw [value_ofFun,← project_zero l]
    exact e.self_of_nhds
  · intro he
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun z =>
      show f (project l z) = 0 by rw [show project l z = 0 by ext; simp [project,h]]; exact he)
end Oka.Grauert.Coordinate
