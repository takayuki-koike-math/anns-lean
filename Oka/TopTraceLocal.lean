module

public import Oka.FibreInterpolationRank

/-! Top cohomological dimension is preserved on any base chart. The local equations need not cut out a single point. -/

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
variable {Z : LocalAdic.Equations S p (P p)} (w : TraceChart.Fits Z)

include c a b hf ht

theorem open_bound (U : Opens Y) (hp : p ∈ U) :
    Adic.AtMost (openLift u U) q (⟨p,hp⟩ : U)
      (moduleSupport (localSource (f := f) M U)) := by
  let _ := U.isOpen.locallyCompactSpace
  let _ := (pre f U).isOpen.locallyCompactSpace
  apply (LocalAdic.on_support (openLift u U) (localSource (f := f) M U)
    q (subScalars U c) ⟨p,hp⟩ (sub_atlas a (pre f U)) (sub_atlas b U) (hf.restrict U)).mpr
  exact fibre_dimension u M q U ⟨p,hp⟩ a (Adic.AtMost.mono u q p ht inter_subset_left)

include hM l w

theorem onto_local (n : ℕ) :
    Function.Surjective (send u q p d P M n) := by
  intro x
  obtain ⟨x,rfl⟩ := (TraceChart.atLevel u q c p d l w hf n).surjective x
  have t := open_bound u q c p a b hf ht Z.U Z.mem
  obtain ⟨v,hv⟩ := Adic.top_lift (openLift u Z.U) q (subScalars Z.U c) Z.x
    (Adic.AtMost.upper _ _ _ t le_rfl) (Subset.refl _) (Open.coherent _ hM) (Adic.mixed Z.list n) x
  obtain ⟨v,rfl⟩ := (LocalAdic.germOpen u M q c p Z).surjective v
  exact ⟨SupportTrace.equiv u.σ c p M hf q v,
    (TraceChart.atLevel_send u q c p d l w hf n v).symm.trans
      (congrArg (TraceChart.atLevel u q c p d l w hf n) hv)⟩

theorem kernel_local (n : ℕ) :
    LinearMap.ker (send u q p d P M n) ≤ multiples u q p M P n := by
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  intro x hx
  obtain ⟨x,rfl⟩ := (TraceFormal.linear u q c p hf).surjective x
  apply (TraceStability.multiples_iff u q c p hf P n x).mpr
  apply (LocalAdic.mem_filtration u M q c p Z x n).mpr
  have t := open_bound u q c p a b hf ht Z.U Z.mem
  apply Adic.top_kernel (openLift u Z.U) q (subScalars Z.U c) Z.x
    (Adic.AtMost.upper _ _ _ t le_rfl) (Subset.refl _) (Open.coherent _ hM) (Adic.mixed Z.list n)
  apply (TraceChart.atLevel u q c p d l w hf n).injective
  exact (TraceChart.atLevel_send u q c p d l w hf n x).trans
    ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
end Oka.Grauert.TopTrace
