module

public import Oka.ForsterJets
public import Oka.AnalyticStalkValue

/-! Control of jets after a local homomorphism out of an arbitrary Stein stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cut Cut.Charts
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
variable {p : X}
open scoped Cut.Charts

variable {R : Type} [CommRing R] {m : Ideal R} {c : ℂ →+* R}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [Context A]

theorem stalk_jets (a : Atlas A) (H : IsStein A) (hp : p ∈ U)
    (φ : StalkRing.stalk A.R p →+* R)
    (hc : ∀ z, φ (StalkRing.global A.R p (a.scalars z)) = c z)
    (hm : ∀ (V : Opens X) (h : p ∈ V) (s : Coeff A.R V),
      A.ev ⟨p,h⟩ s = 0 → φ (StalkRing.germ A.R h s) ∈ m)
    (k : ℕ) (s : ℕ → Coeff A.R U) (hs : Tendsto s atTop (𝓝 0)) :
    Cut.Approx c (m ^ k) (fun n => φ (StalkRing.germ A.R hp (s n))) := by
  obtain ⟨W,i,h,I,r,v,g⟩ := point_near a H hp
  have ht := ((cont_res (A := A) i).tendsto _).comp hs
  rw [map_zero] at ht
  have he := jets (c := c) (m := m) a g (φ.comp (StalkRing.germ A.R h))
    (fun z => by rw [RingHom.comp_apply,const,RingHom.comp_apply,StalkRing.restrict]
                 exact hc z) (fun j => hm W h _ (g.zero j)) k _ ht
  simpa only [RingHom.comp_apply,Function.comp_apply,StalkRing.restrict] using he
end Oka.Grauert.Forster
