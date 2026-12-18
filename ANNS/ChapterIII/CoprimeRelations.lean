module

public import ANNS.ChapterIII.GermRelations
public import ANNS.ChapterIII.LocalDivision

/-! # ANNS III.2.68. Persistence of relative primality on coherent ringed spaces by two-generator relations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace LocalEquation

open QuotientCoherence
open scoped nonZeroDivisors

/-- An implication between two divisibilities at one stalk persists locally.
Only finite generation of the relations of the pair is needed. -/
theorem cancel_near (h : CoherentRing (structureSheaf R))
    {a b : Sections R.space U} (hx : x ∈ U)
    (hc : ∀ c, germAt R hx b ∣ c * germAt R hx a → germAt R hx b ∣ c) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ U) c, germAt R hy b ∣ c * germAt R hy a → germAt R hy b ∣ c := by
  obtain ⟨V,i,hv,L,fl,G,hG⟩ := local_relations h ![a,b] hx
  have hd (l : L) : germAt R hx b ∣ germAt R hv (G l 0) := by
    apply hc
    have he : germAt R hv (G l 0) * germAt R hx a + germAt R hv (G l 1) * germAt R hx b = 0 :=
      (Fin.sum_univ_two _).symm.trans ((hG x hv).relations l)
    rw [eq_neg_of_add_eq_zero_left he]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  filter_upwards [V.isOpen.mem_nhds hv,eventually_all.mpr (fun l ↦ dvd_near hx hv (hd l))]
    with y hy he
  intro hy'
  rintro c ⟨r,hr⟩
  have hh : c * germAt R hy' a + (-r) * germAt R hy' b = 0 := by
    rw [hr]
    ring
  obtain ⟨w,hw⟩ := (hG y hy).spans ![c,-r] (by rw [Fin.sum_univ_two]; exact hh)
  exact (show germAt R hy' b ∣ ∑ l, w l * germAt R hy (G l 0) from
    Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (he l hy' hy) _).trans (dvd_of_eq (hw 0))

theorem coprime_near_coherent [DecompositionMonoid (LocalRing R x)] (h : CoherentRing (structureSheaf R))
    {a b : Sections R.space U} (hb : ∀ p : U, germAt R p.property b ∈ (LocalRing R p.val)⁰)
    (hx : x ∈ U) (hc : IsRelPrime (germAt R hx a) (germAt R hx b)) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, IsRelPrime (germAt R hy a) (germAt R hy b) := by
  filter_upwards [cancel_near (a := a) (b := b) h hx
    (fun _ hd ↦ hc.symm.dvd_of_dvd_mul_right hd)] with y hy
  intro hy'
  rintro d ⟨s,hs⟩ ⟨t,ht⟩
  obtain ⟨r,hr⟩ := hy hy' t (by
    rw [hs,ht,← mul_assoc,mul_comm t d]
    exact dvd_mul_right _ _)
  have e : d*r = 1 := by
    apply sub_eq_zero.mp
    apply (hb ⟨y,hy'⟩).1
    rw [mul_sub,mul_one,mul_left_comm,← hr,← ht,sub_self]
  exact isUnit_of_mul_isUnit_left (show IsUnit (d*r) by rw [e];exact isUnit_one)

end LocalEquation

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
