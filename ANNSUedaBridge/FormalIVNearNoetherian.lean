module

public import ANNSUedaBridge.FormalIVVisibleIdeal
public import ANNSUedaBridge.FormalIVGermInduction

/-! # ANNS IV.2.14. Noetherianity over a Stein compactum from uniform vanishing in the prime case -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open Near (ev ofOpen SteinAround)
variable {h : IsComplexSpace R}

def PrimeTest (R : LocRingSpC) (K : Set R.space) : Prop :=
  ∀ x ∈ K, ∀ D : Ideals R, FiniteNear D x → (D x).IsPrime → UniformAt K D x

theorem local_span (k : PrimeTest R K) (c : IsComplexSpace R) (p : K)
    {I J : Ideal (Near.Sec R K)} (f : J.FG)
    (e : I.map (ev p.property) ≤ J.map (ev p.property)) :
    ∀ᶠ q in 𝓝 p, I.map (ev q.property) ≤ J.map (ev q.property) := by
  obtain ⟨D,l⟩ := visible J f
  have a := of_prime c p.property (k _ p.property) (l _ p.property).1
  obtain ⟨V,v,b⟩ := a univ univ_mem
  filter_upwards [(continuous_subtypeVal.tendsto p).eventually
    (show ∀ᶠ y in 𝓝 p.val, y ∈ V from v)] with q hq
  rw [(l _ q.property).2,Ideal.map_le_iff_le_comap]
  intro s hs
  obtain ⟨U,u,t,rfl⟩ := Near.rep s
  have g : ofSection t p.val ∈ D p.val := by
    rw [ofSection_apply t (u p.property),← (l _ p.property).2]
    exact e (Ideal.mem_map_of_mem (ev p.property) hs)
  have y := b (ofSection t) (fun z hz _ => (ofSection_regular t (u hz)).modulo D) g
    q.val q.property hq
  rw [ofSection_apply t (u q.property)] at y
  exact y

theorem noetherian (k : SteinAround h K) (d : PrimeTest R K) :
    IsNoetherianRing (Near.Sec R K) := by
  let _ := isCompact_iff_compactSpace.mp k.compact
  refine ⟨fun I => ?_⟩
  let P (p : K) (J : Ideal (Near.Sec R K)) :=
    Ideal.map (ev p.property) I ≤ J.map (ev p.property)
  have a (p : K) : ∃ J : Ideal (Near.Sec R K), J ≤ I ∧ J.FG ∧ ∀ᶠ q in 𝓝 p, P q J := by
    let _ := h.noetherian p.val
    obtain ⟨J,l,f,e⟩ := finite_subideal (ev p.property) I
    exact ⟨J,l,f,local_span d h p f e⟩
  obtain ⟨J,l,f,e⟩ := gather I P (fun _ _ _ v u => u.trans (Ideal.map_mono v)) a
  have b : I ≤ J := fun s hs => member k J f s fun y hy =>
    e ⟨y,hy⟩ (Ideal.mem_map_of_mem _ hs)
  exact (le_antisymm l b) ▸ f

end Frisch

end ANNS.ChapterIV.SteinLimit
