module

public import Oka.CurveJump

/-! Local bounds uniform in the degree, including vanishing of all higher torsion contributions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


omit [T1Space Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem zero_free {N : SheafOfModules.{0} B.R} (hz : ZeroOn N V) (hv : p ∈ V) :
    FreeNear N p 0 := by
  let s : Fin 0 → Sec N V := Fin.elim0
  refine ⟨V,hv,Fin 0,inferInstance,s,Fintype.card_fin 0,?_,?_⟩
  · intro W i t y hy
    rw [hz i t]
    exact Submodule.zero_mem _
  · intro W i b _
    exact funext fun j => Fin.elim0 j

omit [T1Space Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem size_zero {N : SheafOfModules.{0} B.R} (hz : ZeroOn N V) (hv : p ∈ V) :
    size c N p = 0 ∧ defect c N p = 0 := by
  have ha := zero_free hz hv
  refine ⟨?_,defect_zero c (injective_of_free c ha)⟩
  obtain ⟨U,hu,I,fi,s,he,hs⟩ := ha
  exact ((rank_criterion c hs.1).mp hs p hu).trans he

include a hf hM

omit [T1Space Y] in
theorem bounded (p : Y) : ∃ (V : Opens Y) (m : ℕ), p ∈ V ∧
    ∀ y ∈ V, ∀ q ≥ m, genericNumber c u M q y = 0 ∧ excess c u M q y = 0 := by
  let _ := c.model.embedding.t2Space
  let _ := c.embedding.locallyCompactSpace
  let _ := c.model.embedding.secondCountableTopology
  obtain ⟨V,m,hv,hz⟩ := grauert_support_vanishing u a c.atlas hf p
  refine ⟨V,m,hv,?_⟩
  intro y hy n hn
  obtain ⟨hr,hd⟩ := size_zero c (hz (L := M) Set.Subset.rfl hM n hn) hy
  exact ⟨by unfold genericNumber rank; rw [hr,Nat.zero_sub],hd⟩

include h

theorem numbers_bounded (p : Y) : ∃ (V : Opens Y) (m : ℕ), p ∈ V ∧
    ∀ y ∈ V, ∀ q ≥ m, numbers c u M q y = 0 ∧ BijectiveAt c u M q a y := by
  obtain ⟨V,m,hv,hz⟩ := bounded c u M a hf hM p
  refine ⟨V,m,hv,?_⟩
  intro y hy n hn
  have he := (hz y hy (n+1) (by omega)).2
  rw [jump_formula c u M n a h hf hM y,(hz y hy n hn).1,(hz y hy n hn).2,he]
  exact ⟨rfl,(excess_iff c u M n a h hf hM y).mp he⟩

end Oka.Grauert.Curve
