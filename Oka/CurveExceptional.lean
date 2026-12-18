module

public import Oka.CurveEuler
public import Oka.DiscreteAnalytic

/-! One closed discrete analytic exceptional set works simultaneously in every degree. -/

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


/-- Failure of the comparison map in at least one nonnegative degree. -/
def exceptional : Set Y := {p | ∃ i, ¬ BijectiveAt c u M i a p}

include a h hf hM

omit h [T1Space Y] in
theorem punctured_excess (p : Y) :
    ∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, y ≠ p → ∀ q, excess c u M q y = 0 := by
  obtain ⟨U,m,hu,hU⟩ := bounded c u M a hf hM p
  have each (i : Fin m) : ∀ᶠ y in 𝓝 p, y ≠ p → excess c u M i y = 0 := by
    obtain ⟨W,hw,_,_,he⟩ := generic c (coherent c u M i a hf hM) p
    filter_upwards [W.isOpen.mem_nhds hw] with y hy hn
    exact defect_zero c (he y hy hn).2
  obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp (eventually_all.mpr each)
  refine ⟨U ⊓ ⟨P,ho⟩,⟨hu,hx⟩,?_⟩
  intro y hy hn i
  by_cases hi : i < m
  · exact hP hy.2 ⟨i,hi⟩ hn
  exact (hU y hy.1 i (le_of_not_gt hi)).2

theorem outside_iff (p : Y) :
    p ∉ exceptional c u M a ↔ ∀ q, excess c u M q p = 0 := by
  change (¬ ∃ i, ¬ BijectiveAt c u M i a p) ↔ _
  push Not
  constructor
  · intro hb i
    cases i with
    | zero => exact excess_zero c u M h p
    | succ i => exact (excess_iff c u M i a h hf hM p).mpr (hb i)
  exact fun he i => (excess_iff c u M i a h hf hM p).mp (he (i+1))

theorem exceptional_near (p : Y) : ∀ᶠ y in 𝓝 p, y ∈ exceptional c u M a → y = p := by
  obtain ⟨V,hv,he⟩ := punctured_excess c u M a hf hM p
  filter_upwards [V.isOpen.mem_nhds hv] with y hy ht
  exact Classical.byContradiction fun hn => (outside_iff c u M a h hf hM y).mpr (he y hy hn) ht

theorem exceptional_closed : IsClosed (exceptional c u M a) := by
  apply isClosed_iff_frequently.mpr
  intro p hp
  obtain ⟨y,hy,he⟩ := (hp.and_eventually (exceptional_near c u M a h hf hM p)).exists
  exact he hy ▸ hy

theorem exceptional_discrete : _root_.IsDiscrete (exceptional c u M a) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp (exceptional_near c u M a h hf hM p)
  exact ⟨P,ho,Set.Subset.antisymm (fun _ h => hP h.1 h.2) (singleton_subset_iff.mpr ⟨hx,hp⟩)⟩

theorem exceptional_analytic : AnalyticSubset B (exceptional c u M a) :=
  c.atlas.analytic_discrete (exceptional_closed c u M a h hf hM)
    (fun p _ => exceptional_near c u M a h hf hM p)

theorem exceptional_finite {K : Set Y} (hk : IsCompact K) :
    (K ∩ exceptional c u M a).Finite :=
  (hk.inter_right (exceptional_closed c u M a h hf hM)).finite
    ((exceptional_discrete c u M a h hf hM).mono inter_subset_right)

end Oka.Grauert.Curve
