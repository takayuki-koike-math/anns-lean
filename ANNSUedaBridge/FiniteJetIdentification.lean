module

public import ANNSUedaBridge.FiniteJetComparison
public import ANNSUedaBridge.FiniteJetComplex

/-! # ANNS IV.2.21–22. Identification with the local representatives of the Chapter III closed subspace -/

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


variable {B A : Opens R.space}

abbrev thick (J : DefiningIdeal R) (n : ℕ) := powerIdeal J (n+1)

theorem thick_support (J : DefiningIdeal R) (n : ℕ) :
    (thick J n).support = J.support := by
  ext x
  rw [DefiningIdeal.mem_support,DefiningIdeal.mem_support,thick,power_at]
  constructor
  · rintro h e
    rw [e,Ideal.top_pow] at h
    exact h rfl
  · intro h e
    apply h
    apply top_unique
    exact e.ge.trans (Ideal.pow_le_self (Nat.succ_ne_zero n))

variable {W : Opens (thick J n).base}

def coincide (J : DefiningIdeal R) (n : ℕ) (p : (thick J n).base) :
    Fiber J n p ≃+* (thick J n).Q p :=
  Ideal.quotEquivOfEq (power_at J (n+1) p.val).symm

theorem coincide_proj (J : DefiningIdeal R) (n : ℕ) (p : (thick J n).base)
    (h : p.val ∈ B) (s : Ringed.Sections R.space B) :
    coincide J n p (Tower.take _ n (germAt R h s)) = (thick J n).proj p h s := rfl

theorem regular_iff (s : Family J n W) :
    Regular J n (U:=W) s ↔ (thick J n).represents.sheafify.pred
      (fun p : W => coincide J n p.val (s p)) := by
  constructor
  · intro v p
    obtain ⟨B,a,u,t⟩ := v p
    obtain ⟨L,h,o,b⟩ := eventually_nhds_iff.mp t
    let V : Opens (thick J n).base := (W ⊓ (thick J n).pre B) ⊓ ⟨L,o⟩
    refine ⟨V,⟨⟨p.property,u⟩,b⟩,homOfLE (inf_le_left.trans inf_le_left),B,
      inf_le_left.trans inf_le_right,a,?_⟩
    intro y
    exact congrArg (coincide J n y.val)
      (h y.val y.property.2 y.property.1.1 y.property.1.2).symm
  intro v p
  obtain ⟨V,u,k,B,i,a,r⟩ := v p
  refine ⟨B,a,i u,?_⟩
  filter_upwards [V.isOpen.mem_nhds u] with y hy
  intro h b
  exact (coincide J n y).injective (r ⟨y,hy⟩).symm

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
