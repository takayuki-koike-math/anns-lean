module

public import ANNSUedaBridge.FiniteJetPowers
public import ANNSUedaBridge.FiniteJetLimit

/-! # ANNS IV.2.21–22. Equality of finite jet values spreads to a neighborhood -/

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

theorem congruence (a : Ringed.Sections R.space B) (b : Ringed.Sections R.space A)
    (u : x ∈ B) (v : x ∈ A)
    (e : Tower.take (J.atPoint x) n (germAt R u a) =
         Tower.take (J.atPoint x) n (germAt R v b)) :
    ∀ᶠ y in 𝓝 x, ∀ (i : y ∈ B) (j : y ∈ A),
      Tower.take (J.atPoint y) n (germAt R i a) =
      Tower.take (J.atPoint y) n (germAt R j b) := by
  let i : B ⊓ A ≤ B := inf_le_left
  let j : B ⊓ A ≤ A := inf_le_right
  let s : Ringed.Sections R.space (B ⊓ A) :=
    R.space.presheaf.map (homOfLE i).op a - R.space.presheaf.map (homOfLE j).op b
  have hs (p) (h : p ∈ B ⊓ A) :
      germAt R h s = germAt R (i h) a - germAt R (j h) b := by
    unfold s
    rw [map_sub,germAt_res,germAt_res]
  have t : germAt R (x:=x) (U:=B ⊓ A) ⟨u,v⟩ s ∈ J.atPoint x ^ (n+1) := by
    rw [hs]
    exact Ideal.Quotient.eq.mp e
  filter_upwards [nearby_power _ s t] with y hy
  intro h k
  apply Ideal.Quotient.eq.mpr
  simpa only [hs] using hy ⟨h,k⟩

theorem locally_equal (s : Sec J n U) (t : Sec J n V) (p : C)
    (h : p ∈ U) (k : p ∈ V) (e : s.val ⟨p,h⟩ = t.val ⟨p,k⟩) :
    ∀ᶠ y in 𝓝 p, ∀ (i : y ∈ U) (j : y ∈ V), s.val ⟨y,i⟩ = t.val ⟨y,j⟩ := by
  obtain ⟨B,a,u,r⟩ := s.property ⟨p,h⟩
  obtain ⟨A,b,v,l⟩ := t.property ⟨p,k⟩
  have g := congruence (J:=J) (n:=n) a b u v
    (((r.self_of_nhds h u).symm.trans e).trans (l.self_of_nhds k v))
  filter_upwards [r,l,continuous_subtypeVal.continuousAt (x:=p) |>.eventually g,
    (Model.onCenter C B).isOpen.mem_nhds (show p ∈ Model.onCenter C B from u),
    (Model.onCenter C A).isOpen.mem_nhds (show p ∈ Model.onCenter C A from v)] with y r' l' g' u' v'
  exact fun i j => (r' i u').trans ((g' u' v').trans (l' j v').symm)

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
