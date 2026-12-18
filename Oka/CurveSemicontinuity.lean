module

public import Oka.CurveComparison
public import Mathlib.Topology.Semicontinuity.Basic

/-! Upper semicontinuity of fibre cohomology, and local constancy with base change off the centre. -/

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


include a h hf hM

theorem generic_comparison (p : Y) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ r ≤ numbers c u M q p, ∀ y ∈ V, y ≠ p →
      numbers c u M q y = r ∧ BijectiveAt c u M q a y := by
  obtain ⟨U,hu,r,hr,hU⟩ := generic c (coherent c u M q a hf hM) p
  obtain ⟨V,hv,_,_,hV⟩ := generic c (coherent c u M (q+1) a hf hM) p
  refine ⟨U ⊓ V,⟨hu,hv⟩,r,hr.trans (size_le_numbers c u M q a h hf hM p),?_⟩
  intro y hy hn
  have hb := (bijective_iff c u M q a h y).mpr (hV y hy.2 hn).2
  exact ⟨((numbers_eq_iff c u M q a h hf hM y).mpr hb).trans (hU y hy.1 hn).1,hb⟩

theorem numbers_upper (p : Y) :
    ∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, numbers c u M q y ≤ numbers c u M q p := by
  obtain ⟨V,hv,r,hr,he⟩ := generic_comparison c u M q a h hf hM p
  refine ⟨V,hv,?_⟩
  intro y hy
  by_cases e : y = p
  · exact le_of_eq (congrArg _ e)
  exact (he y hy e).1.trans_le hr

/-- Upper semicontinuity of ordinary sheaf cohomology along a proper-support family. -/
theorem semicontinuity : UpperSemicontinuous (numbers c u M q) := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun r => isOpen_iff_mem_nhds.mpr ?_
  intro p hp
  obtain ⟨V,hv,he⟩ := numbers_upper c u M q a h hf hM p
  exact mem_of_superset (V.isOpen.mem_nhds hv) fun y hy => lt_of_le_of_lt (he y hy) hp

theorem jump_closed (n : ℕ) : IsClosed {p | n ≤ numbers c u M q p} := by
  simpa only [Set.compl_ofPred,Set.preimage,Set.mem_Iio,not_lt] using
    ((semicontinuity c u M q a h hf hM).isOpen_preimage n).isClosed_compl


/-- Constancy near a point detects freeness of this direct image and base change at the point. -/
theorem constant_iff (p : Y) (r : ℕ) :
    (∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, numbers c u M q y = r) ↔
      FreeNear (Parameter.image u M q) p r ∧ BijectiveAt c u M q a p := by
  obtain ⟨W,hw,_,_,he⟩ := generic_comparison c u M q a h hf hM p
  have ht := coherent c u M q a hf hM
  rw [free_iff c ht.1 p r]
  constructor
  · rintro ⟨V,hv,hV⟩
    obtain ⟨U,hu,hU⟩ := upper c ht.1 p
    obtain ⟨y,hy,hn⟩ := c.other (show p ∈ W ⊓ V ⊓ U from ⟨⟨hw,hv⟩,hu⟩)
    have hb : numbers c u M q p = size c (Parameter.image u M q) p :=
      le_antisymm (by
        rw [hV p hv,← hV y hy.1.2,(numbers_eq_iff c u M q a h hf hM y).mpr
          (he y hy.1.1 hn).2]
        exact hU y hy.2) (size_le_numbers c u M q a h hf hM p)
    refine ⟨⟨W ⊓ V,⟨hw,hv⟩,?_⟩,(numbers_eq_iff c u M q a h hf hM p).mp hb⟩
    intro z hz
    by_cases hn' : z = p
    · exact hn' ▸ hb.symm.trans (hV p hv)
    exact ((numbers_eq_iff c u M q a h hf hM z).mpr (he z hz.1 hn').2).symm.trans (hV z hz.2)
  · rintro ⟨⟨V,hv,hV⟩,hb⟩
    refine ⟨W ⊓ V,⟨hw,hv⟩,?_⟩
    intro z hz
    exact ((numbers_eq_iff c u M q a h hf hM z).mpr
      (if e : z = p then e ▸ hb else (he z hz.1 e).2)).trans (hV z hz.2)

end Oka.Grauert.Curve
