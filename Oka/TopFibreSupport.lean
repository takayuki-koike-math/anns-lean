module

public import Oka.TopFibreResidue

/-! In top degree any proper local ideal detects vanishing. This uses Nakayama on the actual higher direct image and allows nilpotent coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank CohomologicalDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (ht : Adic.AtMost u q p (moduleSupport M))
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (hD : ∀ V, Function.Injective (D.map V))
variable (bound : ∀ y : Y, CohomologicalDimension.relative M y a hf ≤ q)

include c a b hf hM ht l

theorem support :
    p ∈ moduleSupport (Parameter.image u (TraceIdeal.cut u d P M) q) ↔
      p ∈ moduleSupport (Parameter.image u M q) ∩ zeros P := by
  have t := TopTrace.at_quotient u q c p d a b hf hM l ht
  have j := grauert_on_support u a b hf hM q
  have hn := Godement.proper_subset hf (Parameter.epi_support M (TraceIdeal.out u d P M))
  have hN := grauert_on_support u a b hn ((l.pulled u).coherent T d hM) q
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  have nz (kill : ∀ x, morph c p (higher u q (TraceIdeal.out u d P M)) x = 0) :
      p ∉ moduleSupport (Parameter.image u (TraceIdeal.cut u d P M) q) := by
    apply (Adic.stalk_zero_iff c p hN.1).mp
    refine ⟨fun y z => ?_⟩
    obtain ⟨x,rfl⟩ := t.1 y
    obtain ⟨v,rfl⟩ := t.1 z
    exact (kill x).trans (kill v).symm
  constructor
  · intro hp
    constructor
    · by_contra h
      exact nz (fun x => by rw [germ_zero c h x,map_zero]) hp
    · intro h
      apply nz _ hp
      intro x
      apply (t.2 x).mpr
      rw [part_top c _ h]
      exact Submodule.mem_top
  rintro ⟨hp,k⟩
  by_contra hn'
  apply (Adic.stalk_zero_iff c p j.1).mp _ hp
  apply StalkModule.nakayama c _ p D b j.1 _ ((zeros_iff D b P p).mp k) 0
  intro x
  rw [zero_add,pow_one]
  exact (t.2 x).mp (germ_zero c hn' _)

theorem vanishes :
    Subsingleton (target f p (TraceIdeal.cut u d P M) q) ↔
      Subsingleton (target f p M q) ∨ p ∉ zeros P := by
  have hn := Godement.proper_subset hf (Parameter.epi_support M (TraceIdeal.out u d P M))
  rw [TraceFamily.zero_iff u q c p a b hn ((l.pulled u).coherent T d hM),
    TraceFamily.zero_iff u q c p a b hf hM]
  exact (not_congr (support u q c p d a b hf hM l ht)).trans not_and_or

omit l in
theorem closed_zero :
    DegreeGap.Vanishes u d p q M ↔ Subsingleton (target f p M q) := by
  have t := vanishes u q c p d a b hf hM (TraceFormal.point_local D b p) ht
  have e : p ∈ zeros (TraceFormal.pointIdeal D p) := by
    rw [TraceFormal.pointIdeal,zeros_along D isClosed_singleton]
    exact rfl
  exact t.trans (or_iff_left (not_not.mpr e))
end Oka.Grauert.TopFibre
