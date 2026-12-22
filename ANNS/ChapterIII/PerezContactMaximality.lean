module

public import ANNS.ChapterIII.PerezContactClosure
public import ANNS.ChapterIII.PerezContactInterior
public import ANNS.ChapterIII.PerezContactDomain

/-! # ANNS III.3.24. External rotation forces boundary contact. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

open SiegelDisc

/-- Herman's III.3.5 and (248) enlarge an interior compactum whose external
angle is real quadratic. -/
theorem ExternalAngle.larger (ang : ExternalAngle f K θ) (q : RealQuadratic θ)
    (k : SiegelCompactum f K) (a : Admissible f U) (i : K ⊆ U) :
    ∃ V, K ⊂ V ∧ V ⊆ U ∧ IsOpen V ∧ IsSimplyConnected V ∧ MapsTo f V V := by
  obtain ⟨h,g,G,J,r,hg,ex,l,b,c,eq,rot⟩ := ang
  have analytic := Collar.analytic_of_extensions b c hg
  obtain ⟨η,p,t,_,_,u⟩ := theorem_3_5 q.1 q.polynomial analytic rot
  obtain ⟨H,v⟩ := t.univalent_extension
  exact DiscCollar.larger_domain ex k i t v
    (DiscCollar.transport ex.toExterior k a.isOpen i
      (subset_closure.trans a.branches.source) t v b u l eq)

/-- A normalized largest disc contains every simply connected forward invariant
subdomain through zero. Use III.2.176 and Schwarz in the Riemann coordinate. -/
theorem maximal_contains (a : Admissible f U) (q : Irrational θ)
    (d : deriv f 0 = multiplier θ)
    (m : Largest f (multiplier θ) U φ (ENNReal.ofReal R))
    (i : V ⊆ U) (o : IsOpen V) (t : IsSimplyConnected V)
    (z : (0:ℂ) ∈ V) (b : MapsTo f V V) : V ⊆ φ '' ball 0 R := by
  have p : V ≠ univ := by
    intro e
    exact a.bounded.isCompact_closure.ne_univ
      (eq_univ_of_univ_subset (e ▸ i.trans subset_closure))
  obtain ⟨_,_,_,_,_,w,e⟩ := (a.ambient q d).riemann i o t p z b
  have j := m.arbitrary w
  rwa [e,region,eball_ofReal] at j

/-- The local version needs the angle comparison only for this very disc. -/
theorem ContactDisc.contact (c : ContactDisc f θ U φ R)
    (a : Admissible f U) (q : RealQuadratic θ) (d : deriv f 0 = multiplier θ)
    (m : Largest f (multiplier θ) U φ (ENNReal.ofReal R))
    (ang : ExternalAngle f (fill (closure (φ '' ball 0 R))) θ) :
    (closure (φ '' ball 0 R) ∩ frontier U).Nonempty := by
  by_contra avoid
  have i : closure (φ '' ball 0 R) ⊆ U := by
    intro x hx
    by_contra hn
    apply avoid
    refine ⟨x,hx,?_⟩
    rw [a.isOpen.frontier_eq]
    exact ⟨closure_mono c.maps.image_subset hx,hn⟩
  have k := (c.filled a).1
  obtain ⟨V,lt,j,o,t,b⟩ := ang.larger q k a (a.fill_inside isClosed_closure i)
  exact lt.2 ((maximal_contains a q.1 d m j o t (lt.1 k.zero) b).trans
    (subset_closure.trans subset_fill))

end ANNS.ChapterIII.Dynamics.Perez
