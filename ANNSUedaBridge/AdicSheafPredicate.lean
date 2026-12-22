module

public import ANNSUedaBridge.FormalTowerEquiv

/-! # ANNS IV.6.1–4 and IV.6.15. Locally representable sections of the completed structure sheaf -/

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
namespace Model

abbrev Fiber (J : DefiningIdeal R) (p : C) := Tower.Limit (J.atPoint p.val)
abbrev Family (J : DefiningIdeal R) (U : Opens C) := ∀ p : U,Fiber J p.val

/-- Local representability is required at each finite level separately.
The neighborhoods of representability may shrink with the order. -/
def Regular (J : DefiningIdeal R) (f : Family J U) : Prop :=
  ∀ (p : U) (n : ℕ), ∃ (B : Opens R.space) (s : Ringed.Sections R.space B),
    p.val.val ∈ B ∧ ∀ᶠ y in 𝓝 p.val, ∀ (h : y ∈ U) (b : y.val ∈ B),
      level _ n (f ⟨y,h⟩) = Tower.take _ n (germAt R b s)

def predicate (J : DefiningIdeal R) (C : Set R.space) :
    TopCat.LocalPredicate (X:=TopCat.of C) (fun p : C => Fiber J p) where
  pred := Regular J
  res := by
    intro U V i f h p n
    obtain ⟨B,s,b,t⟩ := h ⟨p.val,i.le p.property⟩ n
    refine ⟨B,s,b,?_⟩
    filter_upwards [t] with y hy
    exact fun u => hy (i.le u)
  locality := by
    intro U f h p n
    obtain ⟨V,v,i,r⟩ := h p
    obtain ⟨B,s,b,t⟩ := r ⟨p.val,v⟩ n
    refine ⟨B,s,b,?_⟩
    filter_upwards [t,V.isOpen.mem_nhds v] with y hy hv
    exact fun _ => hy hv

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
