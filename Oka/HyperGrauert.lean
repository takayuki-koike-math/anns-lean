module

public import Oka.HyperInduction
public import Oka.RingedDimensionTheorem
public import Oka.CoherentExtensions
public import Oka.CoherentMaps

/-! Grauert coherence on the full bounded-below derived category with proper coherent cohomology, allowing positive-dimensional fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem stable_coherent (b : IsComplexSpace S c) :
    Hyper.Stable (fun N : SheafOfModules.{0} S => Coherent S N) :=
  ⟨fun z => coherent_zero b.analytic.coherent z,fun e => coherent_via_iso e,
    fun v => kernel_coherent v,fun v h => cokernel_coherent v h.1,
    fun _ h => coherent_extension h⟩

include a b m

theorem hyper_range (l n : ℤ) [K.IsGE l]
    (t : ∀ i, l ≤ i → i ≤ n →
      Coherent R (coh K i) ∧ ProperSupport f (coh K i) ∧ SeparatedOnSupport f (coh K i)) :
    Coherent S ((derivedH (direct σ) n).obj K) :=
  (b.stable_coherent).at_degree (direct σ) K l n
    (fun i e u q _ => a.grauert_on_support b m (t i e u).2.1 (t i e u).2.2 (t i e u).1 q)

theorem hyper_on_support (p : ∀ i, ProperSupport f (coh K i))
    (s : ∀ i, SeparatedOnSupport f (coh K i)) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj K) :=
  b.stable_coherent.all (direct σ) K
    (fun i q => a.grauert_on_support b m (p i) (s i) (t i) q) n

theorem hyper_support [T2Space X] (p : ∀ i, ProperSupport f (coh K i))
    (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj K) :=
  a.hyper_on_support b m K p (fun _ _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t n

theorem hyper_grauert [T2Space X] (p : IsProperMap f) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj K) :=
  a.hyper_support b m K (fun _ => properSupport_of_proper p _) t n
end Oka.Grauert.Ringed.IsComplexSpace
