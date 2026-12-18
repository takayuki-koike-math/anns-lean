module

public import Oka.TopTraceLocal

/-! Without a flatness or Stein condition, the canonical comparison is an isomorphism for every locally finitely generated ideal in top degree and above. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower Stein.Open Locality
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

open TraceIdeal

include c a b hf ht hM

theorem compare_bijective (n : ℕ) :
    Function.Bijective (TraceTower.compare u q p d M l n) := by
  obtain ⟨Z,w⟩ := TraceChart.exists_chart l p
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact kernel_local u q c p d a b hf hM l ht w n (LinearMap.mem_ker.mpr hx)
  · intro x
    obtain ⟨y,rfl⟩ := onto_local u q c p d a b hf hM l ht w n x
    exact ⟨Submodule.Quotient.mk y,rfl⟩

include l in
theorem reduces :
    TraceChange.Reduces u.σ p q (P p) (out u d P M) := by
  have h : TraceChange.Reduces u.σ p q (power D P 1 p) (out u d (power D P 1) M) :=
    (compare_iff u q p d M l 1).mp (compare_bijective u q c p d a b hf hM l ht 1)
  rw [TraceStability.power_one] at h
  exact h

theorem change :
    Function.Bijective (TraceIdeal.reduce u q p d M l) :=
  (TraceIdeal.bijective u q p d (kills u p d M l)).mpr (reduces u q c p d a b hf hM l ht)

include l in
theorem at_quotient :
    At c P (higher u q (out u d P M)) p :=
  (TraceChange.at_iff u q c p hf
    (Godement.proper_subset hf (Parameter.epi_support M (out u d P M))) P _).mp
    (reduces u q c p d a b hf hM l ht)

include l in
theorem lifts (n : ℕ) :
    Function.Surjective (send u q p d P M n) :=
  fun x => by
    obtain ⟨Z,w⟩ := TraceChart.exists_chart l p
    exact onto_local u q c p d a b hf hM l ht w n x
end Oka.Grauert.TopTrace
