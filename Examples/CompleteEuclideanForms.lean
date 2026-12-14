import ANNS.ChapterI.EuclideanGraphDensity
import ANNS.ChapterI.GraphCutoffCriterion

open ANNS ANNS.EuclideanGraph Filter Topology ExteriorDerivative
open scoped Distributions InnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  [MeasurableSpace E] [BorelSpace E] (p : ℕ)
local notation:max "Alt " p:arg => (E [⋀^Fin p]→L[ℝ] ℂ)
local notation:max "Test " p:arg => (Tests E ℂ p ⊤)
local notation:max "Coef " p:arg => (EuclideanSpace ℂ (Fin p → ι))

example : (differential b p).maximal.adjoint=(differential b p).dual.maximal := adjoint b p

example {u v : space b (p+1)} (h : WeakLaplace b (p+1) u v) :
    ∃ a : space b (p+2),∃ c : space b p,⟪u,v⟫_ℂ=(‖a‖:ℂ)^2+(‖c‖:ℂ)^2 ∧
      ∃ f : ℕ → Test (p+1),Tendsto (fun i ↦ includeTest b (p+1) (f i)) atTop (𝓝 u) ∧
        Tendsto (fun i ↦ includeTest b (p+2) (testD E ℂ (p+1) ⊤ (f i))) atTop (𝓝 a) ∧
        Tendsto (fun i ↦ includeTest b p (ExteriorSymbol.testCodifferential ⊤ b p (f i))) atTop (𝓝 c) := by
  obtain ⟨a,c,ha,hc,he⟩ := weak_energy b p h
  exact ⟨a,c,he,joint_density b p ha hc⟩
