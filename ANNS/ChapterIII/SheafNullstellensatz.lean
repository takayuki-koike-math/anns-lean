module

public import ANNS.ChapterIII.GermZeroLocus
public import ANNS.ChapterIII.ClosedWindow

/-! # ANNS III.2.37. The sheaf form of Rückert for singular and nonreduced complex spaces -/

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

theorem support_germ (J : DefiningIdeal R) (s : Fin m → Sec J.asModule U)
    (hs : Spans J.asModule s) (hx : x ∈ U) :
    J.support =ᶠ[𝓝 x] ZeroSet (R := R) (fun i ↦ (s i).val) := by
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact (J.support_eqns s hs ⟨y,hy⟩).trans (zeros_iff (R := R) _ hy).symm

theorem sheaf_stalk (hR : IsComplexSpace R) (J : DefiningIdeal R)
    (hJ : LocallyFinitelyGenerated J.asModule) (x : R.space) :
    (vanishing R J.support).atPoint x = (J.atPoint x).radical := by
  obtain ⟨U,hx,n,s,hs⟩ := hJ x
  rw [vanishing_congr (support_germ J s hs hx),J.atPoint_span s hs hx]
  exact formula_157 hR _ hx

theorem nullstellensatz (hR : IsComplexSpace R) (J : DefiningIdeal R)
    (hJ : LocallyFinitelyGenerated J.asModule) : vanishing R J.support = radical J :=
  (vanishing R J.support).ext_stalk fun p ↦
    (sheaf_stalk hR J hJ p).trans (radical_stalk J p).symm

theorem theorem_2_37_sheaf (hR : IsComplexSpace R) (J : DefiningIdeal R) (hJ : J.IsCoherent) :
    vanishing R J.support = radical J := nullstellensatz hR J hJ.1

theorem local_power (hR : IsComplexSpace R) (J : DefiningIdeal R)
    (hJ : LocallyFinitelyGenerated J.asModule) (s : Sections R.space U) :
    (∀ y : U, y.val ∈ J.support → R.value y s = 0) ↔
    ∀ x ∈ U, ∃ (V : Opens R.space) (j : V ≤ U), x ∈ V ∧ ∃ n : ℕ,
      (R.space.presheaf.map (homOfLE j).op s) ^ n ∈ J.onOpen V := by
  rw [← vanishing_iff, nullstellensatz hR J hJ,DefiningIdeal.onOpen_iff]
  constructor
  · intro h x hx
    have he := h ⟨x,hx⟩
    rw [radical_stalk] at he
    obtain ⟨n,hn⟩ := he
    have ht : germAt R hx (s ^ n) ∈ J.atPoint x := by rw [map_pow]; exact hn
    obtain ⟨V,j,hv,hv'⟩ := (J.germ_mem_iff hx _).mp ht
    exact ⟨V,j.le,hv,n,(map_pow (R.space.presheaf.map j.op).hom s n) ▸ hv'⟩
  intro h y
  rw [radical_stalk]
  obtain ⟨V,j,hv,n,hn⟩ := h y.val y.property
  refine ⟨n,?_⟩
  have he := J.germ_mem hv hn
  change germAt R hv (_ ^ n) ∈ _ at he
  rw [map_pow,germAt_res] at he
  exact he

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
