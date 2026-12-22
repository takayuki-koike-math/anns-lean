module

public import ANNSUedaBridge.IdealPowerProjection

/-! # ANNS IV.6.15, arbitrary dimension. Local ideal membership only over the support -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open RossiTest Coherence QuotientCoherence
namespace FormalPrinciple
attribute [local instance] has_ext
variable {R : LocRingSpC} {I : Type} {B : I → Opens R.space} {U V : Opens R.space}

open Exceptional Contraction Exhaustion Plurisubharmonic.Space
variable {Z : Set R.space} {μ : ℕ}

theorem off_support (h : IsClosed Z) (p : R.space) (hp : p ∉ Z) :
    (vanishing R Z).atPoint p = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have k : germAt R (x:=p) (U:=⊤) trivial 1 ∈ (vanishing R Z).atPoint p := by
    apply (vanishing_germ _ _).mpr
    filter_upwards [h.isOpen_compl.mem_nhds hp] with x hx
    exact fun _ he => (hx he).elim
  rwa [map_one] at k

/-- It is sufficient to check the residual on stalks whose points are in Z.
In particular we need no extension of a μ-jet outside its support. -/
theorem solve (h : IsComplexSpace R) (hz : IsClosed Z)
    (inj : Injective (Rossi.restriction h Z (scalars R) μ 1))
    (cov : iSup B = ⊤) (a : A (O R) B 1) (ha : d (O R) B 1 a = 0)
    (b : A (O R) B 0)
    (hb : ∀ t : Fin 2 → I, ∀ p ∈ Z,∀ hp : p ∈ meet (X:=TopCat.of R.space) B t,
      germAt R hp ((a - d (O R) B 0 b) t) ∈ ((vanishing R Z).atPoint p)^μ) :
    ∃ v : A (O R) B 0, d (O R) B 0 v = a := by
  refine detect (F:=O R) _ (RossiTest.additive h 1 inj) cov a ha b ?_
  funext t
  let T := meet (X:=TopCat.of R.space) B t
  change Oka.Transfer.action (Rossi.toQuotient h Z (scalars R) μ) T ((a - d (O R) B 0 b) t) = 0
  refine killed h _ fun p hp => ?_
  by_cases k : p ∈ Z
  · exact hb t p k hp
  rw [off_support hz p k,Ideal.top_pow]
  exact Submodule.mem_top

end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
