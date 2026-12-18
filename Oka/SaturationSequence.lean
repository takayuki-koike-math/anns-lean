module

public import Oka.SaturationJets
public import Oka.SharpDiscrete

/-! For an increasing family the least stage containing a given germ is upper semicontinuous and its jump sets are analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable (s : Sec M ⊤) (F : ℕ → Submodule (Coeff S ⊤) (Sec M ⊤)) (m : Monotone F)
variable (b : Atlas B) (hM : Coherent S M)

include b D hM

theorem local_join {T : Type} (G : T → Submodule (Coeff S ⊤) (Sec M ⊤)) (p : Y) :
    localSpan c (⨆ t, G t) p = ⨆ t, localSpan c (G t) p := by
  rw [← stalk_eq D c _ b hM,gc.l_iSup,Uniformity.sum_stalk]
  simp only [stalk_eq D c _ b hM]

include m in
theorem exists_stage (h : s ∈ saturate (⨆ n, F n)) (p : Y) :
    ∃ n : ℕ, atPoint c M p s ∈ localSpan c (F n) p := by
  let _ := structureAt c M p
  have t := (mem D c _ b hM s).mp h p
  rw [local_join D c b hM F p] at t
  have k : Monotone (fun i => localSpan c (F i) p) := fun _ _ l => local_mono c (m l) p
  exact (Submodule.mem_iSup_of_directed _ k.directed_le).mp t

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem outside : AnalyticSubset B {y | atPoint c M y s ∉ localSpan c P y} := by
  let v := fun _ : Unit => s
  convert Uniformity.analytic_failure D c b v (family P) hM using 1
  ext y
  let _ := structureAt c M y
  apply not_congr
  refine ⟨fun h => ?_,fun l => l (Uniformity.family_mem c v trivial ())⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h

theorem inside (p : Y) (h : atPoint c M p s ∈ localSpan c P p) :
    ∀ᶠ y in 𝓝 p, atPoint c M y s ∈ localSpan c P y := by
  let v := fun _ : Unit => s
  let _ := structureAt c M p
  have l : Uniformity.spanOf c v p ≤ localSpan c P p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h
  filter_upwards [(Uniformity.inclusion_open D c b v hM (family P)).mem_nhds l] with y hy
  exact hy (Uniformity.family_mem c v trivial ())
end Oka.Grauert.Saturation
