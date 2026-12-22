module

public import ANNS.ChapterIII.ConcaveCharts
public import ANNS.ChapterIII.ManifoldIdentity

/-! # ANNS III.2.149. Constancy near the closure of a relatively compact domain with concave boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Concavity

open ComplexGeometry ComplexTangent Hypersurface Defining Set Metric Filter
open scoped ContDiff Topology ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} {a : ComplexGeometry.Chart X} {U W : Opens X} {x : X} {f : X → ℂ}

theorem DiscBoundary.transfer (d : DiscBoundary A U) (j : x ∈ frontier (U : Set X))
    (b : A.Good f x) (m : IsMaxOn (norm ∘ f) (closure (U : Set X)) x) :
    ∃ y ∈ U, f y = f x := by
  obtain ⟨a,F,k,c,e,t,u⟩ := d x j
  let g := (f ∘ a.e.symm) ∘ F
  have l : g 0 = f x := by simp only [g,Function.comp_apply,e,a.e.left_inv c]
  have h : AnalyticAt ℂ (f ∘ a.e.symm) (F 0) := by
    rw [e]
    exact (Atlas.good_iff k c).mp b
  have p : IsLocalMax (norm ∘ g) 0 := by
    filter_upwards [u] with z hz
    by_cases r : z = 0
    · exact r ▸ le_rfl
    change ‖g z‖ ≤ ‖g 0‖
    rw [l]
    exact m (subset_closure (hz r))
  have q := Complex.eventually_eq_of_isLocalMax_norm
    ((h.comp t).eventually_analyticAt.mono fun _ y => y.differentiableAt) p
  obtain ⟨z,⟨hz,w⟩,i⟩ := (((u.and q).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  exact ⟨a.e.symm (F z),hz i,w.trans l⟩

theorem DiscBoundary.interior_peak (d : DiscBoundary A U)
    (h : ∀ y ∈ closure (U : Set X), A.Good f y) (u : (U : Set X).Nonempty)
    (k : IsCompact (closure (U : Set X))) :
    ∃ y ∈ U, IsLocalMax (norm ∘ f) y := by
  have t : ContinuousOn (norm ∘ f) (closure (U : Set X)) :=
    fun y hy => (h y hy).continuousAt.norm.continuousWithinAt
  obtain ⟨z,j,m⟩ := k.exists_isMaxOn (u.mono subset_closure) t
  have e : ∃ y ∈ U, f y = f z := by
    by_cases p : z ∈ U
    · exact ⟨z,p,rfl⟩
    exact d.transfer (by rw [U.isOpen.frontier_eq]; exact ⟨j,p⟩) (h z j) m
  obtain ⟨y,hy,b⟩ := e
  refine ⟨y,hy,?_⟩
  filter_upwards [U.isOpen.mem_nhds hy] with v hv
  change ‖f v‖ ≤ ‖f y‖
  rw [b]
  exact m (subset_closure hv)

theorem DiscBoundary.constant (d : DiscBoundary A U) (u : (U : Set X).Nonempty)
    (k : IsCompact (closure (U : Set X))) (i : closure (U : Set X) ⊆ W)
    (c : IsPreconnected (W : Set X)) (h : ∀ y ∈ W, A.Good f y) :
    ∃ t : ℂ, ∀ y ∈ W, f y = t := by
  obtain ⟨y,hy,m⟩ := d.interior_peak (fun z j => h z (i j)) u k
  exact ⟨f y, fun _ j => peak h c (i (subset_closure hy)) m j⟩

theorem NegativeBoundary.constant (d : NegativeBoundary A U) (u : (U : Set X).Nonempty)
    (k : IsCompact (closure (U : Set X))) (i : closure (U : Set X) ⊆ W)
    (c : IsPreconnected (W : Set X)) (h : ∀ y ∈ W, A.Good f y) :
    ∃ t : ℂ, ∀ y ∈ W, f y = t :=
  d.discs.constant u k i c h

open ANNS.ChapterII.Ringed
variable {R : LocRingSpC} {V D : Opens R.space}

/-- The original ring of sections on W and its evaluation maps. -/
theorem section_constant (a : IsComplexManifold R)
    (d : NegativeBoundary a.chart.atlas V) (u : (V : Set R.space).Nonempty)
    (k : IsCompact (closure (V : Set R.space))) (i : closure (V : Set R.space) ⊆ D)
    (c : IsPreconnected (D : Set R.space)) (s : Sections R.space D) :
    ∃ t : ℂ, ∀ y : D, R.value (U := D) y s = t := by
  let g := a.chart.sections D s
  obtain ⟨t,h⟩ := d.constant u k i c (f := Atlas.extend (A := a.chart.atlas) g)
    (fun _ j => Atlas.extend_good _ j)
  refine ⟨t,fun y => ?_⟩
  rw [← a.chart.sections_value D s y]
  exact (Atlas.extend_eq (A := a.chart.atlas) g y).symm.trans (h _ y.property)

/-- A section equals the actual constant section, as an equality in the structure sheaf. -/
theorem section_eq (a : IsComplexManifold R)
    (d : NegativeBoundary a.chart.atlas V) (u : (V : Set R.space).Nonempty)
    (k : IsCompact (closure (V : Set R.space))) (i : closure (V : Set R.space) ⊆ D)
    (c : IsPreconnected (D : Set R.space)) (s : Sections R.space D) :
    ∃ t : ℂ, s = constants R.space R.scalar D t := by
  obtain ⟨t,h⟩ := section_constant a d u k i c s
  refine ⟨t,(a.chart.sections D).injective (Subtype.ext (funext fun z => ?_))⟩
  rw [a.chart.sections_value,h,a.chart.sections_value,R.value_const]

theorem constants_bijective (a : IsComplexManifold R)
    (d : NegativeBoundary a.chart.atlas V) (u : (V : Set R.space).Nonempty)
    (k : IsCompact (closure (V : Set R.space))) (i : closure (V : Set R.space) ⊆ D)
    (c : IsPreconnected (D : Set R.space)) :
    Function.Bijective (constants R.space R.scalar D) := by
  constructor
  · obtain ⟨x,hx⟩ := u
    intro z w e
    have t := congrArg (R.value (U := D) ⟨x,i (subset_closure hx)⟩) e
    rwa [R.value_const,R.value_const] at t
  intro s
  obtain ⟨z,hz⟩ := section_eq a d u k i c s
  exact ⟨z,hz.symm⟩

end ANNS.ChapterIII.Cartan.Boundary.Concavity

