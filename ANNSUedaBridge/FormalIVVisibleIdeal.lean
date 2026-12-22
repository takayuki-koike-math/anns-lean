module

public import ANNSUedaBridge.FormalIVPointFlat
public import ANNSUedaBridge.FormalIVGermGenerators
public import ANNSUedaBridge.FormalIVFiniteSubideal

/-! # ANNS IV.2.14. Detecting generators on the compactum by their stalks -/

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

open Near (ev ofOpen restrict SteinAround top_of_one)
variable {h : IsComplexSpace R}

def fromTuple (s : Fin m → Ringed.Sections R.space U) : Ideals R :=
  bundle (fun i => ofSection (s i))

theorem fromTuple_at (s : Fin m → Ringed.Sections R.space U) (u : x ∈ U) :
    fromTuple s x = generatedAt (R := R) s u := by
  simp only [fromTuple,bundle,generatedAt,ofSection_apply _ u]

theorem tuple_finite (s : Fin m → Ringed.Sections R.space U) (u : x ∈ U) :
    FiniteNear (fromTuple s) x :=
  bundle_finite (a := fun i => ofSection (s i)) (fun i => ofSection_regular (s i) u)

theorem tuple_image (s : Fin m → Ringed.Sections R.space U)
    (i : K ⊆ (U : Set R.space)) (y : R.space) (k : y ∈ K) :
    (Ideal.span (range (ofOpen i ∘ s))).map (ev k) = fromTuple s y := by
  rw [Ideal.map_span,← range_comp,fromTuple_at _ (i k)]
  rfl

theorem visible (J : Ideal (Near.Sec R K)) (f : J.FG) :
    ∃ D : Ideals R, ∀ y (k : y ∈ K), FiniteNear D y ∧ J.map (ev k) = D y := by
  obtain ⟨m,a,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp f
  obtain ⟨U,i,s,rfl⟩ := Near.tuple a
  have g : Ideal.span (range (ofOpen i ∘ s)) = J := e
  subst J
  exact ⟨fromTuple s,fun y k => ⟨tuple_finite s (i k),tuple_image s i y k⟩⟩

theorem top_near {J : Ideal (Near.Sec R K)} (f : J.FG) (p : K)
    (b : J.map (ev p.property) = ⊤) :
    ∀ᶠ q in 𝓝 p, J.map (ev q.property) = ⊤ := by
  obtain ⟨D,e⟩ := visible J f
  rw [(e _ p.property).2] at b
  have z := (e _ p.property).1.member (regular_one p.val) (by rw [b]; exact Submodule.mem_top)
  filter_upwards [(continuous_subtypeVal.tendsto p).eventually z] with q hq
  rw [(e _ q.property).2]
  exact top_of_one _ hq

theorem unit_of_finite (k : SteinAround h K) {J : Ideal (Near.Sec R K)} (f : J.FG)
    (w : ∀ p : K, J.map (ev p.property) = ⊤) : J = ⊤ := by
  obtain ⟨m,a,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp f
  obtain ⟨U,i,s,rfl⟩ := Near.tuple a
  have g : Ideal.span (range (ofOpen i ∘ s)) = J := e
  subst J
  have z (y) (ky : y ∈ K) : ∀ᶠ t in 𝓝 y, ∀ u : t ∈ U, generatedAt (R := R) s u = ⊤ := by
    have p := w ⟨y,ky⟩
    rw [tuple_image] at p
    have q := (tuple_finite s (i ky)).member (regular_one y) (by rw [p]; exact Submodule.mem_top)
    filter_upwards [q] with t ht
    intro d
    rw [← fromTuple_at]
    exact top_of_one _ ht
  obtain ⟨V,j,v,l⟩ := Near.neighbourhood z i
  have b := k.unit_tuple (shrinkTuple j s) v (fun y u =>
    (generatedAt_shrink j s u).trans (l y u))
  have q : ofOpen v ∘ shrinkTuple j s = ofOpen i ∘ s := Near.ofOpen_cut v j s
  rwa [q] at b

theorem total (k : SteinAround h K) (J : Ideal (Near.Sec R K))
    (u : ∀ p : K, J.map (ev p.property) = ⊤) : J = ⊤ := by
  let _ := isCompact_iff_compactSpace.mp k.compact
  have a (p : K) : ∃ F : Ideal (Near.Sec R K), F ≤ J ∧ F.FG ∧
      ∀ᶠ q in 𝓝 p, F.map (ev q.property) = ⊤ := by
    let _ := h.noetherian p.val
    obtain ⟨F,l,f,e⟩ := finite_subideal (ev p.property) J
    exact ⟨F,l,f,top_near f p (top_unique ((u p).ge.trans e))⟩
  obtain ⟨F,l,f,e⟩ := gather J (fun (p : K) G => G.map (ev p.property) = ⊤)
    (fun _ _ _ i b => top_unique (b.ge.trans (Ideal.map_mono i))) a
  exact top_unique ((unit_of_finite k f e).ge.trans l)

theorem member (k : SteinAround h K) (J : Ideal (Near.Sec R K)) (f : J.FG)
    (t : Near.Sec R K) (e : ∀ y (hy : y ∈ K), ev hy t ∈ J.map (ev hy)) : t ∈ J := by
  obtain ⟨m,a,r⟩ := Submodule.fg_iff_exists_fin_generating_family.mp f
  have g : Ideal.span (range a) = J := r
  rw [← g]
  apply member_of_denominators
  apply total k
  intro p
  have z := e _ p.property
  rw [← g,Ideal.map_span,← range_comp] at z
  exact flat_denominators a t (k.ev_flat p.property) z

end Frisch

end ANNS.ChapterIV.SteinLimit
