module

public import ANNS.ChapterIII.MarkedTransverse

/-! # ANNS III.2.71–72. Transformation of a differential relation modulo the initial ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable {z v : A} {δ : FieldDer α}
open SurfaceDescent (cancel_unit)
variable {H E J F K : Ideal B} {s w : B} {g : FieldDer β}

theorem scaled_derivative (h : ∀ x ∈ D, δ x ∈ D ⊔ Q)
    (hg : ∀ a, g (f a) = s * f (δ a))
    (w : B) (hw : w ∈ Ideal.map f D) :
    g w ∈ Ideal.map f D ⊔ Ideal.span {s} * Ideal.map f Q := by
  let L := Ideal.map f D ⊔ Ideal.span {s} * Ideal.map f Q
  change g w ∈ L
  rw [Ideal.map] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨v,hv,u,hu,he⟩ := Submodule.mem_sup.mp (h a ha)
    rw [hg,← he,map_add,mul_add]
    exact L.add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hv)))
      (Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mem_map_of_mem f hu)))
  | zero => rw [g.zero]; exact L.zero_mem
  | add u v _ _ hu hv => rw [g.add]; exact L.add_mem hu hv
  | smul r v hv ih =>
    change g (r*v) ∈ L
    rw [g.mul]
    exact L.add_mem (L.mul_mem_left r ih)
      (L.mul_mem_right _ (Ideal.mem_sup_left (show v ∈ Ideal.map f D from hv)))

theorem divided_derivative (hr : s ∈ nonZeroDivisors B) (ht : s ∣ g s)
    (h : ∀ x ∈ D, δ x ∈ D ⊔ Q) (hg : ∀ a, g (f a) = s * f (δ a))
    (e : Ideal.map f D = Ideal.span {s} ^ (n+1) * J)
    (v : Ideal.map f Q = Ideal.span {s} ^ n * K) (w : B) (hw : w ∈ J) :
    g w ∈ J ⊔ K := by
  obtain ⟨u,hu⟩ := ht
  have hv : s ^ (n+1) * w ∈ Ideal.map f D := by
    rw [e,Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_mul.mpr ⟨w,hw,rfl⟩
  have hu' := scaled_derivative h hg _ hv
  rw [e,v,← mul_assoc,← pow_succ',← Ideal.mul_sup,Ideal.span_singleton_pow] at hu'
  have eq : g (s^(n+1) * w) =
      s^(n+1) * (g w + (↑(n+1 : ℕ) * u) * w) := by
    rw [g.mul,g.pow,hu]
    ring
  have hq : g w + (↑(n+1 : ℕ) * u) * w ∈ J ⊔ K := by
    rw [← divide_cancel (pow_mem hr (n+1)) (P := Ideal.span {s^(n+1)}) rfl (J ⊔ K),
      mem_principal,← eq]
    exact hu'
  exact ((J ⊔ K : Ideal B).add_mem_iff_left
    (Ideal.mem_sup_left (J.mul_mem_left _ hw))).mp hq

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
