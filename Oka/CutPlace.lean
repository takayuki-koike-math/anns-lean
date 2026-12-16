module

public import Oka.CutJetControl
public import Oka.CutEmbedding

/-! Local ambient coordinates, with an entire representative for every section on the coordinate patch. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]


theorem small_open (p : W) {P : W → Prop} (h : ∀ᶠ x in 𝓝 p, P x) :
    ∃ (L : Opens X) (k : L ≤ W), p.val ∈ L ∧ ∀ x : L, P (Opens.inclusion k x) := by
  obtain ⟨S,e,ho,hp⟩ := mem_nhds_iff.mp h
  refine ⟨⟨Subtype.val '' S,W.isOpen.isOpenMap_subtypeVal _ ho⟩,?_,
    ⟨p,hp,rfl⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · rintro ⟨x,y,hy,rfl⟩; exact e hy

structure Place (A : Functions X) (W : Opens X) where
  n : ℕ
  j : W → Fin n → ℂ
  cont : Continuous j
  pull : ∀ {L : Opens X} (i : L ≤ W) (g : (Fin n → ℂ) → ℂ),
    (∀ p : L, AnalyticAt ℂ g (j (Opens.inclusion i p))) →
    ∃ a : Coeff A.R L, ∀ p : L, A.ev p a = g (j (Opens.inclusion i p))
  ext : ∀ a : Coeff A.R W, ∃ b : Entire.E (Fin n → ℂ), ∀ p : W, Entire.val b (j p) = A.ev p a

open Stein.Open in
theorem place [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] {d : ℕ}
    (H : SteinOpen A W) (D : EmbeddingDimensionLE (onOpen A W) d) : Nonempty (Place A W) := by
  let _ := W.isOpen.locallyCompactSpace
  obtain ⟨t,_,_,_,he⟩ := IsStein.closed_embedding H D
  refine ⟨⟨_,_,(onOpen A W).tuple_cont t,?_,?_⟩⟩
  · intro L i g hg
    obtain ⟨b,hb⟩ := IsStein.calculus H t (down W L) g (fun x hx => hg ⟨x.val,hx⟩)
    exact ⟨ρ A.R (down_le W i) b,fun p => (A.res (down_le W i) p b).trans
      (hb ⟨Opens.inclusion i p,p.property⟩)⟩
  intro a
  obtain ⟨f,hf,hv⟩ := he (ρ A.R (up_le W) a)
  exact ⟨Entire.ofFun f (fun v => hf v trivial),fun p => (hv p).trans (A.res (up_le W) _ _)⟩

namespace Place
variable (D : Place A W)
abbrev V := Fin D.n → ℂ

theorem local_pull (p : W) {g : D.V → ℂ} (h : AnalyticAt ℂ g (D.j p)) :
    ∃ (L : Opens X) (i : L ≤ W), p.val ∈ L ∧ ∃ b : Coeff A.R L,
      ∀ x : L, A.ev x b = g (D.j (Opens.inclusion i x)) := by
  obtain ⟨L,k,hp,e⟩ := small_open p ((D.cont.tendsto _).eventually h.eventually_analyticAt)
  exact ⟨L,k,hp,D.pull k g e⟩

end Place

end Oka.Grauert.Cut
