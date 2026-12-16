module

public import Oka.CutFamilies

/-! Exactness on finite products with nonconstant fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Summation
variable {I : Type} [Fintype I] {E F : I → Type}
variable [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (F i)]
variable {D : ∀ i, Space (E i)} {T : ∀ i, Space (F i)}
variable {a : ∀ i, Axis (E i) (F i)}


def familyAxis (a : ∀ i, Axis (E i) (F i)) : Axis (∀ i, E i) (∀ i, F i) where
  coord := AddMonoidHom.pi (fun i => (a i).coord.comp (Pi.evalAddMonoidHom E i))
  term n := AddMonoidHom.pi (fun i => ((a i).term n).comp (Pi.evalAddMonoidHom E i))

theorem rapid_iff {x : Grid → ∀ i, E i} :
    (Space.family D).rapid x ↔ ∀ i, (D i).rapid (fun p => x p i) := by
  let _ : ∀ i, MetricSpace (E i) := fun i => (D i).metric
  let _ : ∀ i, Module ℝ (E i) := fun i => (D i).real
  constructor
  · intro h i r hr he
    exact ((continuous_apply i).tendsto (0 : ∀ i, E i)).comp (h r hr he)
  · intro h r hr he
    exact tendsto_pi_nhds.mpr fun i => h i r hr he

omit [Fintype I] in
theorem family_diff (x : Grid → ∀ i, E i) (i : I) :
    (a i).diff (fun p => x p i) = fun p => (familyAxis a).diff x p i := by
  funext p
  simp only [Axis.diff,prev]
  split <;> rfl

theorem family_eval {x : Grid → ∀ i, E i} {y : ℕ → ∀ i, F i} :
    Eval (Space.family T) (familyAxis a) x y ↔
      ∀ j, Eval (T j) (a j) (fun p => x p j) (fun i => y i j) := by
  let _ : ∀ i, MetricSpace (F i) := fun i => (T i).metric
  constructor
  · intro h j i
    exact (h i).map (Pi.evalAddMonoidHom _ j) (continuous_apply j)
  · intro h i
    change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, (familyAxis a).term n (x (i,n))) atTop (𝓝 (y i))
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [Finset.sum_apply]
    exact h j i

theorem family_graph (h : ∀ i, Graph (D i) (T i) (a i)) :
    Graph (Space.family D) (Space.family T) (familyAxis a) where
  onto y hy := by
    let _ : ∀ i, MetricSpace (F i) := fun i => (T i).metric
    choose v hv he using fun j : I => (h j).onto (fun i => y i j)
      (((continuous_apply j).tendsto (0 : ∀ i, F i)).comp hy)
    exact ⟨fun p j => v j p,rapid_iff.mpr hv,family_eval.mpr he⟩
  kernel x hx he := by
    choose y hy ey using fun j : I => (h j).kernel _ (rapid_iff.mp hx j) (family_eval.mp he j)
    let v := fun p j => y j p
    exact ⟨v,rapid_iff.mpr hy,funext fun p => funext fun i =>
      congrFun ((ey i).trans (family_diff v i)) p⟩
  vanishes x hx := by
    apply family_eval.mpr
    intro i
    rw [← family_diff]
    exact (h i).vanishes _ (rapid_iff.mp hx i)
  growth x hx := by
    apply rapid_iff.mpr
    intro i
    rw [← family_diff]
    exact (h i).growth _ (rapid_iff.mp hx i)
  injective x hx e := by
    have z (i : I) := (h i).injective _ (rapid_iff.mp hx i) (by rw [family_diff,e]; rfl)
    exact funext fun p => funext fun i => congrFun (z i) p

end Oka.Grauert.Cut
