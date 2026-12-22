module

public import ANNS.ChapterIII.CenterIdealEvaluate

/-! # ANNS III.2.71–72. Local numerical hypotheses commute with extension preserving the residue -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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

theorem Initial.map (a : Initial ν D P m) (f : A →+* B) (he : μ.comp f = ν) :
    Initial μ (Ideal.map f D) (Ideal.map f P) m := by
  obtain ⟨hd,n,s,hs,h⟩ := a
  refine ⟨?_,n,f ∘ s,by rw [hs,Ideal.map_span,range_comp],fun w hw => ?_⟩
  · rw [← Ideal.map_pow]
    exact Ideal.map_mono hd
  obtain ⟨F,hf,ha,hb⟩ := h w hw
  refine ⟨MvPolynomial.map f F,hf.map f,?_,?_⟩
  · have hv := Ideal.mem_map_of_mem f ha
    rw [Ideal.map_sup,Ideal.map_mul,Ideal.map_pow,map_eval] at hv
    have hl : Ideal.map f (RingHom.ker ν) ≤ RingHom.ker μ := by
      rw [Ideal.map_le_iff_le_comap,← he]
      exact le_rfl
    exact (sup_le_sup le_rfl (Ideal.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (hl hx) hy) : Ideal.map f D ⊔
      Ideal.map f (RingHom.ker ν) * Ideal.map f P ^ m ≤ _) hv
  rwa [eval₂_map,he]

def Criterion (ν : A →+* ℂ) (D P : Ideal A) (m : ℕ) : Prop :=
  Reduces D P m ∨ Initial ν D P m

theorem Criterion.map (a : Criterion ν D P m) (f : A →+* B) (he : μ.comp f = ν) :
    Criterion μ (Ideal.map f D) (Ideal.map f P) m :=
  a.imp (fun h => h.map f) (fun h => h.map f he)

theorem Criterion.equality [IsDomain B] [IsLocalRing B] (a : Criterion ν D P m)
    (f : A →+* B) (he : μ.comp f = ν) (hu : ∀ z : B, μ z ≠ 0 → IsUnit z)
    (hp : (Ideal.map f P).IsPrincipal) (hn : Ideal.map f P ≠ ⊥) :
    Ideal.map f D = Ideal.map f P ^ m :=
  a.elim (fun h => h.equality f hp hn) (fun h => h.equality f he hu hp hn)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
