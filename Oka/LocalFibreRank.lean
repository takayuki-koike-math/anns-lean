module

public import Oka.LocalDetection
public import Oka.AdicRank

/-! Every order has finite-dimensional cohomology. Liftable classes bound the lengths of the local stalk jets on both sides. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hp : P.closedAt D)
variable (hc : (D.map ⊤).comp c = b.scalars)


include a b hf hM hp hc

omit [SecondCountableTopology Y] in
theorem finite_level (n : ℕ) : FiniteDimensional ℂ (cohomology u M q c p P n) := by
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  have h : FiniteDimensional ℂ (stalkPiece u M q c p P n) :=
    Adic.finite_direct (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list
      (sub_atlas a (pre f P.U)) (sub_atlas b P.U) (hf.restrict P.U) (Open.coherent _ hM)
      hp (subScalars_map P.U b c hc) n
  exact Module.Finite.of_surjective _ (excision u M q c p P a hp n).surjective

theorem bounds (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ q : ℕ,
      FiniteDimensional ℂ (jet u M q c p I n) ∧
      Module.finrank ℂ (liftable u M q c p P n) ≤ Module.finrank ℂ (jet u M q c p I n) ∧
      Module.finrank ℂ (jet u M q c p I n) ≤ Module.finrank ℂ (liftable u M q c p P (k+n)) := by
  obtain ⟨r,h⟩ := estimates u M c p P a hp b hf hM n
  obtain ⟨j,e⟩ := finite_test u M c p P a hp b hf hM n
  refine ⟨r,fun k hk q => ?_⟩
  have := finite_level u M q c p P a b hf hM hp hc (k+n)
  obtain ⟨ht,hle⟩ := Adic.finite_quotient _ _ (h k hk q).1
  refine ⟨ht,?_,hle.trans (Submodule.finrank_mono (extend u M q c p P a hp _))⟩
  rw [(e j le_rfl q).2,← change_range]
  exact LinearMap.finrank_range_le _

theorem finite_jet (n : ℕ) : FiniteDimensional ℂ (jet u M q c p I n) := by
  obtain ⟨r,h⟩ := bounds u M c p P a b hf hM hp hc n
  exact (h r le_rfl q).1

end Oka.Grauert.LocalAdic
