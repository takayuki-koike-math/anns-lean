module

public import Oka.HyperCompactPush
public import Oka.HyperLerayLinear
public import Oka.HyperProperDegree

/-! Relative Morse inequalities with no upper bound, and the Euler characteristic computed on the target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
universe w w' w₁ w₂
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c)
variable (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R ⊤))]
variable [HasDerivedCategory.{w₂} (ModuleCat.{0} (Coeff S ⊤))]
open AnalyticSpace.Cohomology.Double
open scoped Topology ENat

include m in
theorem euler_push : eulerChar K d = eulerChar ((direct σ).rightDerivedFunctorPlus.obj K) c := by
  unfold eulerChar
  exact congrArg (weightSum sign) (funext fun i => congrArg Nat.cast (lerayGroup m K i).finrank_eq)

variable [T2Space Y]

omit [HasDerivedCategory.{w₁} (ModuleCat.{0} (Coeff R ⊤))]
  [HasDerivedCategory.{w₂} (ModuleCat.{0} (Coeff S ⊤))] in
theorem compact_degree (h : ∀ i, IsCompact (moduleSupport (coh K i))) (n : ℤ) :
    IsCompact (moduleSupport ((derivedH (direct σ) n).obj K)) := by
  obtain ⟨l,e⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp e
  apply ((compactFamily Y).test S).diagonal (direct σ) K l n
  intro i _ _
  have g := (h i).image f.hom.continuous
  exact g.of_isClosed_subset (support_closed _) ((support_direct_closure σ _ _).trans
    g.isClosed.closure_eq.le)

include a b m

theorem push_morse (l : ℤ) [K.IsGE l] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, SeparatedOnSupport f (coh K i))
    (t : ∀ i, Coherent R (coh K i)) :
    Numeric.Morse l (sheafSum ((direct σ).rightDerivedFunctorPlus.obj K) c l) (fun n => Module.finrank ℂ ↥(group K d n)) := by
  let _ := b.analytic.locallyCompact
  let _ := lower_bound (direct σ) K l
  have e := hyper_morse_of_t2 ((direct σ).rightDerivedFunctorPlus.obj K) b l (compact_degree (σ := σ) K h)
    (a.hyper_on_support b m K (fun i => properSupport_of_compact f (h i)) s t)
  exact e.replace (fun _ _ => rfl) (fun i _ => (lerayGroup m K i).finrank_eq.symm)

theorem push_characteristic (u : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, SeparatedOnSupport f (coh K i))
    (t : ∀ i, Coherent R (coh K i)) :
    eulerChar K d = weightSum sign (fun i => sheafChi c ((derivedH (direct σ) i).obj K)) := by
  obtain ⟨p,v,n,g⟩ := compact_push a b m K u h s t
  rw [euler_push m K]
  exact characteristic _ b n p (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) v
end Oka.Grauert.Hyper
