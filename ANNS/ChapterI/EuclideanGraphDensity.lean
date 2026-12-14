module

public import ANNS.ChapterI.EuclideanMaximalExterior

/-! # I.8.63. All-degree graph density and the weak energy identity on Euclidean space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.EuclideanGraph

open Filter Topology MeasureTheory TopologicalSpace ExteriorSymbol ExteriorDerivative
open scoped InnerProductSpace SchwartzMap Laplacian Distributions ContDiff Classical ComplexConjugate
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  [MeasurableSpace E] [BorelSpace E] (p : ℕ)
local notation:max "Alt " p:arg => (E [⋀^Fin p]→L[ℝ] ℂ)
local notation:max "Test " p:arg => (Tests E ℂ p ⊤)
local notation:max "Coef " p:arg => (EuclideanSpace ℂ (Fin p → ι))

/-- Graph norm density for d, including degree zero. -/
theorem d_density {u : space b p} {v : space b (p+1)}
    (h : (u,v) ∈ (differential b p).maximal.graph) :
    ∃ f : ℕ → Test p,Tendsto (fun i ↦ includeTest b p (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ includeTest b (p+1) (testD E ℂ p ⊤ (f i))) atTop (𝓝 v) := by
  rw [(differential b p).maximal_graph (dense b (p+1))] at h
  cases p with
  | zero =>
    exact (differential b 0).single_density (zeroPair b) (dense b 1)
      (fun _ ↦ map_zero _) (noDefect_zero b) h
  | succ p =>
    exact (differential b (p+1)).single_density (differential b p).dual
      (dense b _) (testD_square E ℂ p ⊤) (hodge_noDefect b (p+1)) h

theorem codifferential_density {u : space b (p+1)} {w : space b p}
    (h : (u,w) ∈ (differential b p).dual.maximal.graph) :
    ∃ f : ℕ → Test (p+1),Tendsto (fun i ↦ includeTest b (p+1) (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ includeTest b p (testCodifferential ⊤ b p (f i))) atTop (𝓝 w) :=
  (differential b p).dual.single_density (differential b (p+1)) (dense b _) (codiff_square b p)
    ((differential b (p+1)).swap_noDefect (differential b p).dual rfl (hodge_noDefect b (p+1)))
    (((differential b p).dual.maximal_graph (dense b p) _ _).mp h)

theorem joint_density {u : space b (p+1)} {v : space b (p+2)} {w : space b p}
    (hd : (u,v) ∈ (differential b (p+1)).maximal.graph)
    (hc : (u,w) ∈ (differential b p).dual.maximal.graph) :
    ∃ f : ℕ → Test (p+1),Tendsto (fun i ↦ includeTest b (p+1) (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ includeTest b (p+2) (testD E ℂ (p+1) ⊤ (f i))) atTop (𝓝 v) ∧
      Tendsto (fun i ↦ includeTest b p (testCodifferential ⊤ b p (f i))) atTop (𝓝 w) :=
  (differential b (p+1)).joint_density (differential b p).dual rfl (dense b _) (dense b _)
    (hodge_noDefect b (p+1))
    (((differential b (p+1)).maximal_graph (dense b _) _ _).mp hd)
    (((differential b p).dual.maximal_graph (dense b _) _ _).mp hc)

/-- Distributional equality tested on arbitrary compactly supported smooth p-forms. -/
def WeakLaplace (u v : space b p) :=
  ∀ x : Test p,⟪includeTest b p (testLaplace ⊤ b p x),u⟫_ℂ=⟪includeTest b p x,v⟫_ℂ

theorem weak_energy {u v : space b (p+1)} (h : WeakLaplace b (p+1) u v) :
    ∃ a : space b (p+2),∃ c : space b p,
      (u,a) ∈ (differential b (p+1)).maximal.graph ∧
      (u,c) ∈ (differential b p).dual.maximal.graph ∧
      ⟪u,v⟫_ℂ=(‖a‖:ℂ)^2+(‖c‖:ℂ)^2 := by
  obtain ⟨a,c,ha,hc,he⟩ := (differential b (p+1)).joint_energy
    (differential b p).dual rfl (hodge_noDefect b (p+1)) (u:=u) (v:=v) h
  exact ⟨a,c,((differential b (p+1)).maximal_graph (dense b _) _ _).mpr ha,
    ((differential b p).dual.maximal_graph (dense b _) _ _).mpr hc,he⟩

theorem weak_energy_zero {u v : space b 0} (h : WeakLaplace b 0 u v) :
    ∃ a : space b 1,(u,a) ∈ (differential b 0).maximal.graph ∧ ⟪u,v⟫_ℂ=(‖a‖:ℂ)^2 := by
  obtain ⟨a,ha,he⟩ := (differential b 0).energy (hodge_noDefect b 0) (u:=u) (v:=v) h
  exact ⟨a,((differential b 0).maximal_graph (dense b _) _ _).mpr ha,he⟩

end ANNS.EuclideanGraph
