module

public import ANNS.ChapterIII.CupLocalChains

/-! # Splitting relative chains over an open pair -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


namespace LocalChains
open ChartedSubdivision SubcomplexChains

open SingularSubdivision

def sd (A : Atlas M) (p : ℕ) : C A p →ₗ[ℤ] C A p :=
  restrictLinear (charted A) (charted A) p p (subdivision M p) (fun _ h => subdivide A p h)

def prism (A : Atlas M) (p : ℕ) : C A p →ₗ[ℤ] C A (p+1) :=
  restrictLinear (charted A) (charted A) p (p+1) (correction M p) (fun _ h => correct A p h)

variable {U V : Set M}

theorem sd_mem {z : C A p} (h : z ∈ loc A U p) : sd A p z ∈ loc A U p := by
  apply (inclusion_mem_preimage_iff (charted A) (SmallSingular.inSubset M U) _ _).mpr
  rw [sd,inclusion_restrictLinear]
  exact subdivision_preserves_subset M U p ((inclusion_mem_preimage_iff _ _ _ _).mp h)

theorem prism_mem {z : C A p} (h : z ∈ loc A U p) : prism A p z ∈ loc A U (p+1) := by
  apply (inclusion_mem_preimage_iff (charted A) (SmallSingular.inSubset M U) _ _).mpr
  rw [prism,inclusion_restrictLinear]
  exact correction_preserves_subset M U p ((inclusion_mem_preimage_iff _ _ _ _).mp h)

theorem d_sd (z : C A (p+1)) : d p (sd A (p+1) z) = sd A p (d p z) := by
  apply inclusion_injective (charted A) p
  unfold sd d
  rw [inclusion_boundary,inclusion_restrictLinear,inclusion_restrictLinear,inclusion_boundary]
  exact subdivision_boundary M p _

theorem d_prism (z : C A (p+1)) :
    d (p+1) (prism A (p+1) z) = z - sd A (p+1) z - prism A p (d p z) := by
  apply inclusion_injective (charted A) (p+1)
  unfold sd prism d
  rw [map_sub,map_sub,inclusion_boundary,inclusion_restrictLinear,inclusion_restrictLinear,
    inclusion_restrictLinear,inclusion_boundary]
  exact correction_boundary M p _

theorem sd_sup {z : C A p} (h : z ∈ loc A U p ⊔ loc A V p) :
    sd A p z ∈ loc A U p ⊔ loc A V p := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,sd_mem hx,_,sd_mem hy,rfl⟩

theorem prism_sup {z : C A p} (h : z ∈ loc A U p ⊔ loc A V p) :
    prism A p z ∈ loc A U (p+1) ⊔ loc A V (p+1) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,prism_mem hx,_,prism_mem hy,rfl⟩

theorem eventually_two (hu : IsOpen U) (hv : IsOpen V) {z : C A p}
    (hz : z ∈ loc A (U ∪ V) p) :
    ∃ N, ((sd A p)^N) z ∈ loc A U p ⊔ loc A V p := by
  let B : Bool → Set M := fun i => if i then U else V
  have ho : ∀ i,IsOpen (B i) := by rintro (_|_); exact hv; exact hu
  have hl : chains (small A B) p ≤ loc A U p ⊔ loc A V p := by
    rw [← SimplicialChains.supported_subcomplex]
    apply SimplicialChains.supported_le
    intro s hs
    obtain ⟨i,hi⟩ := (SmallSingular.mem_cover_iff M B _ s.val).mp hs
    cases i
    · exact Submodule.mem_sup_right (gen_loc (s:=s) (U:=V) hi)
    · exact Submodule.mem_sup_left (gen_loc (s:=s) (U:=U) hi)
  suffices e : loc A (U ∪ V) p ≤
      Subdivision.eventuallySmall (loc A U p ⊔ loc A V p) (sd A p) (fun _ h => sd_sup h)
    from e hz
  apply loc_le
  intro s hs
  have hc : ∀ x, ∃ i,s.val.down.hom x ∈ B i := by
    intro x
    rcases hs x with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨N,hN⟩ := eventually_small_generator_relative M B ho p s.val hc
  refine ⟨N,hl ((inclusion_mem_preimage_iff (charted A) (SmallSingular.cover M B) _ _).mpr ?_)⟩
  have e (r : ℕ) : ((inclusion (charted A)).f p).hom (((sd A p)^r) (generator s)) =
      ((subdivision M p)^r) (generator s.val) := by
    induction r with
    | zero =>
      rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
      exact SimplicialChains.pushforward_generator (charted A).ι p s
    | succ r ih =>
      rw [pow_succ',pow_succ' (subdivision M p),mul_apply_eq_comp,mul_apply_eq_comp]
      exact (inclusion_restrictLinear (charted A) (charted A) p p (subdivision M p)
        (fun _ h => subdivide A p h) _).trans (congrArg (subdivision M p) ih)
  rw [e]
  exact hN

/-- Relative small chains: if the boundary already splits, only a
boundary in the union needs to be added to split the chain itself. -/
theorem split_chain (hu : IsOpen U) (hv : IsOpen V) {z : C A (p+1)}
    (hz : z ∈ loc A (U ∪ V) (p+1)) (hd : d p z ∈ loc A U p ⊔ loc A V p) :
    ∃ x ∈ loc A U (p+1), ∃ y ∈ loc A V (p+1), ∃ b ∈ loc A (U ∪ V) (p+2),
      z = x + y + d (p+1) b := by
  obtain ⟨N,hN⟩ := eventually_two hu hv hz
  suffices h : ∃ b ∈ loc A (U ∪ V) (p+2),z - d (p+1) b ∈ loc A U (p+1) ⊔ loc A V (p+1) by
    obtain ⟨b,hb,e⟩ := h
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp e
    exact ⟨x,hx,y,hy,b,hb,by rw [he,sub_add_cancel]⟩
  induction N generalizing z with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hN
    exact ⟨0,Submodule.zero_mem _,by rwa [map_zero,sub_zero]⟩
  | succ N ih =>
    rw [pow_succ,mul_apply_eq_comp] at hN
    obtain ⟨b,hb,h⟩ := ih (sd_mem hz) (by rw [d_sd]; exact sd_sup hd) hN
    refine ⟨b + prism A (p+1) z,Submodule.add_mem _ hb (prism_mem hz),?_⟩
    rw [map_add,d_prism,show z - (d (p+1) b + (z - sd A (p+1) z - prism A p (d p z))) =
      sd A (p+1) z - d (p+1) b + prism A p (d p z) by abel]
    exact Submodule.add_mem _ h (prism_sup hd)

end LocalChains
end ANNS.ChapterIII.IntersectionCup
