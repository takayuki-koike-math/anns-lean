module

public import Oka.SupportDimensionZero
public import Oka.SupportCardBound

/-! The finite-fibre locus on the support is open. The numbers of points of finite fibres are locally uniformly bounded. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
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
open Cartan Remmert Fibres Adic
variable (M) (p : Y)

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M)
variable (hM : Coherent R M)


omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include a hf in
theorem separates_near (h : (moduleSupport M ∩ Fiber f p).Finite) :
    ∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, Interpolates A f y (moduleSupport M) := by
  obtain ⟨U,hU,hs⟩ := separate_finite a h
  obtain ⟨V,hv,hc⟩ := hf.neighbourhood U (fun x hx e => hU ⟨hx,e⟩)
  exact ⟨V,hv,fun _ hy => interpolate_carried a hs (support_closed M) hy
    (fun x hx he => hc x he hx)⟩

include a b hf hM

include T in
theorem locally_bounded (g : Map A B f) :
    ∃ (V : Opens Y) (_ : p ∈ V) (m : ℕ), ∀ y ∈ V,
      (moduleSupport M ∩ Fiber f y).Finite → (moduleSupport M ∩ Fiber f y).ncard ≤ m := by
  have hi := support_analytic_thickening T a hM
  have hs : moduleSupport (QuotientSheaf A (moduleSupport M)) ⊆ moduleSupport M := by
    rw [quotient_support,(support_closed M).closure_eq]
  have he := proper_on_support g a b (hf.mono hs) (quotient_coherent a hi) 0
  obtain ⟨V,hv,m,t⟩ := interpolating_bound g
    (coherent_via_iso (zeroth g.ringMap _).symm he).1 p
  refine ⟨V,hv,m,fun y hy h => ?_⟩
  obtain ⟨W,hw,hs⟩ := separates_near M y a hf h
  exact (t y hy (hs y hw)).2

include T in
theorem finite_isOpen (g : Map A B f) : IsOpen {y | (moduleSupport M ∩ Fiber f y).Finite} := by
  have hi := support_analytic_thickening T a hM
  have hs : moduleSupport (QuotientSheaf A (moduleSupport M)) ⊆ moduleSupport M := by
    rw [quotient_support,(support_closed M).closure_eq]
  have he := proper_on_support g a b (hf.mono hs) (quotient_coherent a hi) 0
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨V,hv,t⟩ := separates_near M y a hf hy
  exact mem_of_superset (V.isOpen.mem_nhds hv) fun z hz =>
    finite g (coherent_via_iso (zeroth g.ringMap _).symm he).1 (t z hz)

def locus (T : Thickening R A) (g : Map A B f) : Opens Y :=
  ⟨_,finite_isOpen (T := T) M a b hf hM g⟩

theorem on_locus {K : SheafOfModules.{0} R}
    (hZ : moduleSupport K ⊆ moduleSupport M) (hK : Coherent R K) (q : ℕ) :
    ZeroOn (Parameter.image u K (q+1)) (locus M a b hf hM T g) :=
  zeroOn_iff.mpr fun y hy => vanishing u M y a b hf hy _ (Nat.zero_lt_succ q) K hZ hK

theorem locus_iff (U : Opens Y) : U ≤ locus M a b hf hM T g ↔
    ∀ (K : SheafOfModules.{0} R), moduleSupport K ⊆ moduleSupport M → Coherent R K →
      ZeroOn (Parameter.image u K 1) U := by
  refine ⟨fun i _ hZ hK => ZeroOn.mono (on_locus u M a b hf hM hZ hK 0) i,?_⟩
  intro h y hy
  exact (degree_one u M y a b hf hM).mpr fun K hZ hK => ZeroOn.le_off (h K hZ hK) hy

end Oka.Grauert.SupportedFibres
