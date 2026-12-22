module

public import ANNS.ChapterIII.SurfaceLocusLower

/-! # ANNS III.2.71–72. A residual colength bound and its principal base case -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates Cartier Cartier.Pullback LocalEquation
open QuotientCoherence (germAt)
open IsLocalRing PointBlowup PointPrincipal
open scoped ENat
open ANNS.ChapterIII.Coherence
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {n m k : ℕ} {I : DefiningIdeal R} {x : R.space} {W : Set R.space}
    {U V : Opens R.space} {Q : Ideal A} {J : Ideal B}

/-- After one principal factor is removed the residual ideal is supported
at the closed point and has colength at most n. -/
def Bound (Q : Ideal A) (n : ℕ) : Prop :=
  ∃ a : A, ∃ D : Ideal A, Q = Ideal.span {a} * D ∧
    maximalIdeal A ≤ D.radical ∧ Order.coheight D ≤ (n : ℕ∞)

theorem Bound.of_principal (h : Q.IsPrincipal) (n : ℕ) : Bound Q n := by
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp h
  refine ⟨a,⊤,by rw [Ideal.mul_top]; exact ha,le_top.trans Ideal.le_radical,?_⟩
  rw [Order.coheight_top]
  exact zero_le

theorem Bound.principal (h : Bound Q 0) : Q.IsPrincipal := by
  obtain ⟨a,D,he,_,hd⟩ := h
  rw [Nat.cast_zero] at hd
  have hm : IsMax D := Order.coheight_eq_zero.mp (le_antisymm hd (zero_le))
  have ht : D = ⊤ := top_unique (hm le_top)
  rw [he,ht,Ideal.mul_top]
  exact ⟨⟨_,rfl⟩⟩

theorem Bound.mono (h : Bound Q n) (e : n ≤ m) : Bound Q m := by
  obtain ⟨a,D,he,hm,hd⟩ := h
  exact ⟨a,D,he,hm,hd.trans (Nat.cast_le.mpr e)⟩

theorem of_radical [IsNoetherianRing A] (h : maximalIdeal A ≤ Q.radical) :
    Bound Q (Order.coheight Q).toNat := by
  refine ⟨1,Q,?_,h,(ENat.natCast_toNat (finite_colength h).ne).ge⟩
  rw [Ideal.span_singleton_one,Ideal.top_mul]

theorem Bound.near (h : IsComplexSpace R) (hi : I.FiniteAt x)
    (a : Bound (I.atPoint x) n) : ∀ᶠ y in 𝓝 x, y ∈ bad I → y = x := by
  obtain ⟨b,D,he,hd,_⟩ := a
  obtain ⟨U,hu,f,rfl⟩ := R.space.presheaf.exists_germ_eq b
  have hl : ∀ z ∈ (vanishing R {x}).atPoint x, ∃ k : ℕ,
      germAt R hu f * z ^ k ∈ I.atPoint x := by
    rw [point_stalk]
    intro z hz
    obtain ⟨k,hk⟩ := hd hz
    rw [he]
    exact ⟨k,Ideal.mem_span_singleton_mul.mpr ⟨_,hk,rfl⟩⟩
  filter_upwards [U.isOpen.eventually_mem hu,
    upper_near hi (f := f) hu (he.le.trans Ideal.mul_le_left),
    lower_near h (one_analytic h x) hu hl] with y hy h₁ h₂
  intro hb
  by_contra e
  exact hb ⟨⟨_,le_antisymm (h₁ hy) ((Ideal.span_singleton_le_iff_mem _).mpr (h₂ hy e))⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
