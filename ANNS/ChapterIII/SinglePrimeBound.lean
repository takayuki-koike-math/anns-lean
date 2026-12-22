module

public import ANNS.ChapterIII.DisplayAddition
public import ANNS.ChapterIII.PrimeLocalDisplay
public import ANNS.ChapterIII.SiuAnalyticInputs

/-! # ANNS III.2.103. The upper bound for one coefficient follows from III.2.99 and III.2.102 -/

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

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

open Plurisubharmonic LelongNumber Integration.Lelong

variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}


theorem Represents.prime_lower [NeZero n] (hs : Represents h a C K U₀ S)
    (ht : IsIntegral h a C K P.val (n-1) W₀) (hc : 0 < c)
    (hv : Represents h a C K (U₀ - (c:ℂ) • W₀) S') (hx : x ∈ P.val) :
    c ≤ currentNumber S x := by
  obtain ⟨U,hxU,u,hu⟩ := cuts_near h P x
  obtain ⟨p,rfl,hp⟩ := hs
  obtain ⟨r,rfl,hr⟩ := hv
  let d : Chart R.space := ⟨n,a.coord x⟩
  let V := (p.domain x ⊓ r.domain x) ⊓ U
  have hm : x ∈ V := ⟨⟨p.center x,r.center x⟩,hxU⟩
  have hz : a.coord x x ∈ region d V := Atlas.mem_coords (a.mem x) hm
  have hi : V ≤ p.domain x := inf_le_left.trans inf_le_left
  have hj : V ≤ r.domain x := inf_le_left.trans inf_le_right
  have hk : V ≤ U := inf_le_right
  have hb := ((hp x).mono (region_le d hi)).lower
    ((hu.displays ht x).mono (region_le d hk)) hc ((hr x).mono (region_le d hj)) hz
  have hm' : PotentialCurrent.Potential (region d U)
      (Poles.single ∘ (u ∘ (a.coord x).symm)) := (hu.valid a).local (a.admitted x)
  rw [LelongNumber.scaled (hm'.valid (region_le d hk hz)) PotentialCurrent.factor_pos] at hb
  have hL := hu.lower a hxU hx
  rw [Atlas.lelong_chart (a.admitted x) (a.mem x)] at hL
  rw [p.lelong_eq x (p.center x),Atlas.lelong_chart (a.admitted x) (a.mem x)]
  calc
    c ≤ c * number (Poles.single ∘ (u ∘ (a.coord x).symm)) (a.coord x x) :=
      le_mul_of_one_le_right hc.le hL
    _ = 2 * Real.pi * (c * (PotentialCurrent.factor *
        number (Poles.single ∘ (u ∘ (a.coord x).symm)) (a.coord x x))) := by
      unfold PotentialCurrent.factor
      have hπ := Real.pi_pos.ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

theorem prime_bound (hl : LocalPotentials h a C K) (hn : 0 < n) :
    PrimeBound h a C K := by
  let _ : NeZero n := ⟨hn.ne'⟩
  intro T S _ hs P H ht c hc hv
  rcases hc.eq_or_lt with rfl | hc
  · exact divisorial_nonneg h a hn S P
  obtain ⟨S',hs'⟩ := hl _ hv
  exact le_weight fun _ hx ↦ hs.prime_lower ht hc hs' hx

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
