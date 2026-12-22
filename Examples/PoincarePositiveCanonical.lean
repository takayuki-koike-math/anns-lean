import ANNS.ChapterIII.PoincarePositiveCanonical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

open Filter Set ANNS.ChapterIII ComplexTangent ComplexGeometry
open Atlas Tangent PoincareDescent FubiniStudy Bidegree Bidegree.WithFrame
open scoped Topology
noncomputable section

example (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f Uniformization.unit)
    (hm : MapsTo f Uniformization.unit Uniformization.unit) {a : ℂ}
    (ha : a ∈ Uniformization.unit) :
    ‖deriv f a‖ * (1 - ‖a‖^2) ≤ 1 - ‖f a‖^2 :=
  derivative_bound hf hm ha

example (e : diskAtlas.Biholo diskAtlas) (x : disk) :
    coefficient (-1) 2 (diskChart x) =
      ‖fderiv ℂ (vector e.e) (diskChart x) (Pi.single 0 1) 0‖ ^ 2 *
        coefficient (-1) 2 (diskChart (e.e x)) :=
  disk_invariant e x

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

example : IsCoveringMap (PoincareDescent.projection hp u) :=
  projection_covers hp u

example (y : Y) : PoincareDescent.projection hp u (u.e y) = p y :=
  proj_value hp u y

example (y : Y) : A.Admits ⟨1,liftChart hp u y⟩ := lift_admitted hp u y

example (i j : Y) (x : X) (hi : x ∈ (liftChart hp u i).source)
    (hj : x ∈ (liftChart hp u j).source) :
    ∃ d : diskAtlas.Biholo diskAtlas, d.e (sheet hp u i x) = sheet hp u j x ∧
      ⇑((liftChart hp u i).symm.trans (liftChart hp u j)) =ᶠ[𝓝 (liftChart hp u i x)]
        vector d.e :=
  local_deck hp u hi hj

example (i j : Y) (x : X) (hi : x ∈ (liftChart hp u i).source)
    (hj : x ∈ (liftChart hp u j).source) :
    coefficient (-1) 2 (liftChart hp u i x) =
      ‖fderiv ℂ ((liftChart hp u i).symm.trans (liftChart hp u j))
        (liftChart hp u i x) (Pi.single 0 1) 0‖ ^ 2 * coefficient (-1) 2 (liftChart hp u j x) :=
  coefficient_change hp u hi hj

variable (b : A.Pure 1) (g : (bundle b).data.Metric)
example (i x : X) (hx : x ∈ (b.coord i).source) :
    (dualMetric b g).lengthSq (PoincareDescent.dz b i) x = (g.lengthSq (curveDisplay b i) x)⁻¹ :=
  dual_length b g hx

example (i : X) :
    (dualMetric b g).lineTheta (PoincareDescent.dz b i) = -g.lineTheta (curveDisplay b i) :=
  dual_theta b g i

variable [ConnectedSpace X]
local notation "bD" => PoincareDescent.pure hp u

example : A.Equivalent (PoincareDescent.atlas hp u) := equivalent hp u

example (i : X) {z : H 1} (hz : z ∈ ((bD).coord i).target) :
    (descended hp u).lengthSq (curveDisplay bD i) (((bD).coord i).symm z) =
      poincare.lengthSq (curveDisplay disk_pure origin) (diskChart.symm z) :=
  from_disk hp u i hz

example (i : X) {z : H 1} (hz : z ∈ ((bD).coord i).target) :
    (cover hp u).curvatureAt i z = -omegaCoeff (-1) 2 z :=
  curvature hp u i hz

example (i : X) {z : H 1} (hz : z ∈ ((bD).coord i).target) :
    (cover hp u).curvatureAt i z =
      ((-2 / (1 - ‖z 0‖ ^ 2)^2 : ℝ) : ℂ) • volume 1 :=
  formula hp u i hz

example (i : X) {z : H 1} (hz : z ∈ ((bD).coord i).target) :
    Fundamental.Positive (-(cover hp u).curvatureAt i z) :=
  negative hp u i hz

example (i : X) {z : H 1} (hz : z ∈ ((bD).coord i).target) :
    (positiveDual hp u).lengthSq (PoincareDescent.dz bD i) (((bD).coord i).symm z) = (1 - ‖z 0‖^2)^2 / 2 :=
  canonical_length hp u i hz

example (i : X) {z : H 1} (hz : z ∈ ((bD).coord i).target) :
    evaluate (PoincareDescent.dz bD i).domain z (Complex.I • (positiveDual hp u).lineTheta (PoincareDescent.dz bD i)) =
      omegaCoeff (-1) 2 z :=
  canonical_curvature hp u i hz

example : (positiveDual hp u).IsPositive := canonical_positive hp u

end

#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.gap
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.gap_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.norm_flip_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.derivative_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.derivative_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.vector
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.vector_value
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.scalar_value
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.scalar_maps
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.vector_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.scalar_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.scalar_deriv
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_invariant
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.contractible_disk
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.projection
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.projection_covers
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.proj_value
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.deck_holomorphic
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.deck_at
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.sheet
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.sheet_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.sheet_inverse
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.sheet_hol
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.sheet_proj
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.liftChart
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.lift_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.lift_admitted
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.lift_inside
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.hits
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.index
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.index_spec
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.atlas
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.pure
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.equivalent
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.toDiskCharts
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.local_deck
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.coefficient_change
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.cover
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.descended
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.local_length
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.from_disk
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.formula
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.negative
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dz
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dz_base
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dz_domain
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dz_change
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.reciprocal
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dualMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dual_length
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dual_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dual_phi
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dual_theta
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.dual_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.positiveDual
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.canonical_length
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.canonical_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.canonical_positive
