module

public import ANNSUedaBridge.AdicGermEntry

/-! # ANNS IV.2.21–22. Finite quotients restricted to a specified center -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace JetStage

abbrev Fiber (J : DefiningIdeal R) (n : ℕ) (p : C) := Tower.Jet (J.atPoint p.val) n
abbrev Family (J : DefiningIdeal R) (n : ℕ) (U : Opens C) := ∀ p : U,Fiber J n p.val

/-- Sections of the restriction to the center of O / J^(n+1).
A local representative is an actual holomorphic section of O. -/
def Regular (J : DefiningIdeal R) (n : ℕ) (f : Family J n U) : Prop :=
  ∀ p : U, ∃ (B : Opens R.space) (s : Ringed.Sections R.space B),
    p.val.val ∈ B ∧ ∀ᶠ y in 𝓝 p.val, ∀ (h : y ∈ U) (b : y.val ∈ B),
      f ⟨y,h⟩ = Tower.take _ n (germAt R b s)

def predicate (J : DefiningIdeal R) (n : ℕ) (C : Set R.space) :
    TopCat.LocalPredicate (X:=TopCat.of C) (fun p : C => Fiber J n p) where
  pred := Regular J n
  res := by
    intro U V i f h p
    obtain ⟨B,s,b,t⟩ := h ⟨p.val,i.le p.property⟩
    refine ⟨B,s,b,?_⟩
    filter_upwards [t] with y hy
    exact fun u => hy (i.le u)
  locality := by
    intro U f h p
    obtain ⟨V,v,i,r⟩ := h p
    obtain ⟨B,s,b,t⟩ := r ⟨p.val,v⟩
    refine ⟨B,s,b,?_⟩
    filter_upwards [t,V.isOpen.mem_nhds v] with y hy hv
    exact fun _ => hy hv

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
