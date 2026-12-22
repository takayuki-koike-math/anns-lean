module

public import ANNSUeda.LinearComparison

/-! # ANNS IV.8.13. Local division by a coordinate of a defining cover. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y] {D : Set Y}
  {J K : Type} {Ω : Set X} {Ψ : Set Y} {F : X → Y} {G : Y → X}

/-- A defining equation generates all vanishing germs, also with a
different initial domain for the function being divided. -/
theorem divideAt (A : Cover C J Ω) (i : J) {U : Set X} (hU : IsOpen U)
    {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f U)
    (hz : ∀ y ∈ C ∩ U, f y = 0) (hp : p ∈ C ∩ (A.domain i ∩ U)) :
    ∃ (V : Set X) (a : X → ℂ), IsOpen V ∧ p ∈ V ∧ V ⊆ A.domain i ∩ U ∧
      ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ a V ∧
      ∀ x ∈ V, f x = A.coord i x * a x := by
  let W := A.domain i ∩ U
  have hw : IsOpen W := (A.isOpen i).inter hU
  have hg := (A.holomorphic i).mono (show W ⊆ A.domain i from inter_subset_left)
  have hk := hf.mono (show W ⊆ U from inter_subset_right)
  have he : Ideal.span {Main.scalarPointGerm W hw (A.coord i) hg p hp.2} = ideal C p := by
    rw [Main.scalarPointGerm_restrict (A.domain i) W (A.isOpen i) hw inter_subset_left
      (A.coord i) (A.holomorphic i) p hp.2]
    exact A.generates i p ⟨hp.1,hp.2.1⟩
  have hm := scalarPointGerm_mem_center_of_vanishing_anywhere C W hw f hk
    (fun y hy => hz y ⟨hy.1,hy.2.2⟩) p hp.2
  obtain ⟨V,a,hV,hpV,hs,ha,h⟩ := exists_local_factor_of_center_power C W hw (A.coord i)
    f hg hk p hp.2 he 1 (by rwa [pow_one])
  refine ⟨V,a,hV,hpV,hs,ha,fun x hx => ?_⟩
  simpa only [pow_one] using h hx

/-- A vanishing germ generates if some defining equation factors through it. -/
theorem generates_of_local_division (A : Cover C J Ω) (i : J) {U : Set X} (hU : IsOpen U)
    {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f U)
    (hz : ∀ y ∈ C ∩ U, f y = 0) (hp : p ∈ C ∩ (A.domain i ∩ U))
    {V : Set X} (hV : IsOpen V) (hv : p ∈ V) {a : X → ℂ}
    (ha : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ a V)
    (he : ∀ᶠ x in 𝓝 p, A.coord i x = f x * a x) :
    Ideal.span {Main.scalarPointGerm U hU f hf p hp.2.2} = ideal C p := by
  apply le_antisymm
  · exact (Ideal.span_singleton_le_iff_mem _).mpr
      (scalarPointGerm_mem_center_of_vanishing_anywhere C U hU f hf hz p hp.2.2)
  rw [show ideal C p = _ from (A.generates i p ⟨hp.1,hp.2.1⟩).symm]
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  refine Ideal.mem_span_singleton'.mpr ⟨Main.scalarPointGerm V hV a ha p hv,?_⟩
  rw [mul_comm]
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ x in 𝓝ˢ ({p} : Set X), f x * a x = A.coord i x
  rw [nhdsSet_singleton]
  exact he.mono (fun _ h => h.symm)

end
end ANNS.ChapterIV.SmoothCurve
