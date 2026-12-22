module

public import ANNS.ChapterIII.LeviDirection
public import ANNS.ChapterIII.QConvexReduction

/-! # ANNS III.2.154. A proper function with one positive complex direction at critical points suffices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1570000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.Direction

open ComplexTangent Plurisubharmonic Plurisubharmonic.Chain ComplexGeometry
open ComplexGeometry.AnalyticGeometry ComplexGeometry.AnalyticGeometry.Exhaustion
open Filter Set ANNS.ChapterII.Ringed
open scoped Topology ContDiff
variable {n : ℕ} {X : Type} [TopologicalSpace X] {C : Atlas X}
    {u : X → ℝ} {x : X} {t r : ℝ}

/-- The positive direction is only needed in one chart at each critical point. -/
def Critical (d : C.Pure n) (u : X → ℝ) : Prop :=
  ∀ x, fderiv ℝ (u ∘ (d.coord x).symm) (d.coord x x) = 0 →
    ∃ v, 0 < quad (u ∘ (d.coord x).symm) (d.coord x x) v

def region (C : Atlas X) (n : ℕ) (u : X → ℝ) (t : ℝ) : Set X :=
  {x | ∃ a : OpenPartialHomeomorph X (H n), C.Admits ⟨n,a⟩ ∧ x ∈ a.source ∧
    Improved (u ∘ a.symm) t (a x)}

theorem region_mono (i : t ≤ r) : region C n u t ⊆ region C n u r := by
  rintro x ⟨a,h,j,k⟩
  exact ⟨a,h,j,k.mono i⟩

theorem in_chart (d : C.RealCOn ∞ u univ) {a : OpenPartialHomeomorph X (H n)}
    (h : C.Admits ⟨n,a⟩) (j : x ∈ a.source) :
    ContDiffAt ℝ 2 (u ∘ a.symm) (a x) := by
  have k : ContDiffAt ℝ ∞ (u ∘ a.symm) (a x) := (Atlas.realC_iff h j).mp (d x trivial)
  exact k.of_le (by simp)

theorem region_open (d : C.RealCOn ∞ u univ) (n : ℕ) (t : ℝ) :
    IsOpen (region C n u t) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨a,h,j,k⟩
  filter_upwards [a.open_source.mem_nhds j,
    (a.continuousAt j).eventually (k.near (in_chart d h j))] with y hy b
  exact ⟨a,h,hy,b⟩

variable {d : C.Pure n}

theorem Critical.cover (e : Critical d u) (x : X) :
    ∃ t, x ∈ region C n u t := by
  obtain ⟨t,b⟩ := improve (e x)
  exact ⟨t,d.coord x,d.admitted x,d.mem x,b⟩

theorem Critical.uniform (e : Critical d u) (h : C.RealCOn ∞ u univ)
    {K : Set X} (k : IsCompact K) : ∃ t, K ⊆ region C n u t :=
  k.elim_directed_cover (region C n u) (region_open h n)
    (fun x _ => mem_iUnion.mpr (e.cover x))
    (fun i j => ⟨max i j,region_mono (le_max_left _ _),region_mono (le_max_right _ _)⟩)

theorem Critical.sequence (e : Critical d u) (h : C.RealCOn ∞ u univ)
    (l : Exhausts u) (p : ∀ x, 0 ≤ u x) :
    ∃ b : ℕ → ℝ, ∀ x, Pointwise C .strong n (Growth.change b ∘ u) x := by
  have k (j : ℕ) := e.uniform h (l ((j : ℝ) + 1))
  choose b hb using k
  refine ⟨b,fun x => ?_⟩
  let j := ⌊u x⌋₊
  have w : x ∈ closure {y | u y < (j : ℝ) + 1} :=
    subset_closure (Nat.lt_floor_add_one (u x))
  obtain ⟨a,i,m,f⟩ := hb j w
  have y : (u ∘ a.symm) (a x) = u x := congrArg u (a.left_inv m)
  apply (chart_iff i m).mpr
  exact f.post (in_chart h i m)
    ((Growth.smooth b).contDiffAt.of_le (by simp)) (Growth.first_pos _ _)
    (Growth.control b (by rw [y]; exact Nat.floor_le (p x)))

theorem Critical.completion {R : LocRingSpC} (m : IsComplexManifold R)
    {d : m.chart.atlas.Pure n} {v : R.space → ℝ} (e : Critical d v)
    (h : m.chart.atlas.RealCOn ∞ v univ) (l : Exhausts v) (p : ∀ x, 0 ≤ v x) :
    QComplete (example_2_31_i m) .strong n := by
  obtain ⟨b,i⟩ := e.sequence h l p
  refine (manifold_complete m).mpr ⟨Growth.change b ∘ v,?_,post_exhausts l (Growth.unbounded b),i⟩
  exact (Potentials.manifold_Ck m isOpen_univ).mp
    (smooth_post ((Potentials.manifold_Ck m isOpen_univ).mpr h) (Growth.smooth b))

end ANNS.ChapterIII.QConvexity.Direction
