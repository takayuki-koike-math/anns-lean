module

public import Oka.RingedChartSections

/-! Local analytic presentations descend along open charts of sheaves of complex algebras. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.OpenChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Ringed.Arrow R S f}
variable {U V W : Opens X} {P Q L : Opens Y} {x : X}
variable {A : Functions X} {B : Functions Y} {T : Thickening R A}
variable {π : S ⟶ B.R} {g : Grauert.Map A B f}
variable {E : Thickening S B} {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {u : Layers.Lift T E g}

theorem presentedAt (e : OpenChart u.σ) (h : PresentedAt T d x) (k : Preserves u d c) :
    PresentedAt E c (f x) := by
  obtain ⟨Z,o,D,b,i,μ,a⟩ := h
  let G (y : Y) := Σ z : Z, baseStalk D z →+* stalk S y
  let α (t : X) : G (f t) := ⟨i t,(e.equiv t).symm.toRingHom.comp (μ t)⟩
  let β (y : Y) : G y :=
    ⟨i x,(global S y).comp (c.comp (StalkRing.eval (unthick D) (i x)))⟩
  obtain ⟨r,w⟩ := extend_data (G := G) e.embedding.injective α β
  refine ⟨Z,o,D,b,fun y => (r y).1,fun y => (r y).2,?_⟩
  constructor
  · change Tendsto (fun y => (r y).1) (𝓝 (f x)) (𝓝 (r (f x)).1)
    rw [← e.embedding.map_nhds_eq x,tendsto_map'_iff,w x]
    change Tendsto (fun t => (r (f t)).1) (𝓝 x) (𝓝 (i x))
    simpa only [w,α] using (show Tendsto i (𝓝 x) (𝓝 (i x)) from a.cont)
  · rw [w]
    exact (e.equiv x).symm.surjective.comp a.onto
  · rw [← e.embedding.map_nhds_eq x,eventually_map]
    filter_upwards [a.residue] with t ht
    rw [w t]
    intro z
    refine (eval_pullAt u t _).symm.trans ?_
    exact (congrArg (StalkRing.eval T t) ((e.equiv t).apply_symm_apply (μ t z))).trans (ht z)
  · rw [← e.embedding.map_nhds_eq x,eventually_map]
    filter_upwards [a.constants] with t ht
    rw [w t]
    intro z
    apply e.scalar_inj t
    exact ((e.equiv t).apply_symm_apply _).trans ((ht z).trans (k t z).symm)
  intro v hv
  rw [w x] at hv
  apply e.sectionAt
  apply (a.sections v hv).congr
  filter_upwards with t
  rw [w t]
  exact ((e.equiv t).apply_symm_apply _).symm
end Oka.Grauert.Ringed.OpenChart
