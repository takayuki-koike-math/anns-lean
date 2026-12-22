module

public import ANNS.ChapterIII.CenterIdealInitial

/-! # ANNS III.2.71–72. Evaluating a normal initial form after division by the exceptional equation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open PointPrincipal IsLocalRing
open scoped nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {P D : Ideal A} {m r n : ℕ}

open MvPolynomial
variable {ν : A →+* ℂ} {μ : B →+* ℂ} {s : Fin r → A}

theorem remove_error (f : A →+* B) (he : μ.comp f = ν)
    (hu : ∀ z : B, μ z ≠ 0 → IsUnit z)
    {t u : B} (hp : Ideal.map f P = Ideal.span {t})
    {a : A} (ha : a ∈ D ⊔ RingHom.ker ν * P ^ m)
    (hv : f a = t ^ m * u) (hw : μ u ≠ 0) :
    t ^ m ∈ Ideal.map f D := by
  have hb := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_sup,Ideal.map_mul,Ideal.map_pow,hp,Ideal.span_singleton_pow,hv] at hb
  obtain ⟨z,hz,y,hy,eq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,hc,hc'⟩ := Ideal.mem_mul_span_singleton.mp hy
  have hl : Ideal.map f (RingHom.ker ν) ≤ RingHom.ker μ := by
    rw [Ideal.map_le_iff_le_comap,← he]
    exact le_rfl
  have heq : t ^ m * (u - c) = z := by
    rw [mul_sub,mul_comm _ c,← eq]
    rw [show c * t ^ m = y from hc',add_sub_cancel_right]
  have hunit : IsUnit (u - c) := hu _ (by rw [map_sub,RingHom.mem_ker.mp (hl hc),sub_zero]; exact hw)
  exact (Ideal.mul_unit_mem_iff_mem _ hunit).mp (heq.symm ▸ hz)

theorem Initial.equality [IsDomain B] [IsLocalRing B] (a : Initial ν D P m)
    (f : A →+* B) (he : μ.comp f = ν) (hu : ∀ z : B, μ z ≠ 0 → IsUnit z)
    (hp : (Ideal.map f P).IsPrincipal) (hn : Ideal.map f P ≠ ⊥) :
    Ideal.map f D = Ideal.map f P ^ m := by
  obtain ⟨hd,r,s,hs,H⟩ := a
  have hl := Ideal.map_mono (f := f) hd
  rw [Ideal.map_pow] at hl
  refine le_antisymm hl ?_
  have eq : Ideal.map f P = Ideal.span (range (f ∘ s)) := by
    rw [hs,Ideal.map_span,range_comp]
  rw [eq] at hp hn
  obtain ⟨t,v,ht,hv,i,hi⟩ := normalized (f ∘ s) hp hn
  have hw : μ ∘ v ≠ 0 := by
    intro e
    have h := congrFun e i
    simp [hi] at h
  obtain ⟨F,hf,ha,hb⟩ := H _ hw
  obtain ⟨u,hu',hc⟩ := initial_value f he hf hv
  rw [eq,ht,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem]
  exact remove_error f he hu (eq.trans ht) ha hu' (hc.symm ▸ hb)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
