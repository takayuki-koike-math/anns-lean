module

public import ANNS.ChapterIII.CupRelativeSplit

/-! # Gluing and detecting integral classes supported on compact sets -/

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

variable {K L : Set M}

def rel (A : Atlas M) (K : Set M) (p : ℕ) : Submodule ℤ (C A (p+1)) :=
  (loc A Kᶜ p).comap (d p)

def nullRel (A : Atlas M) (K : Set M) (p : ℕ) : Submodule ℤ (C A p) :=
  loc A Kᶜ p ⊔ (d p).range

theorem rel_iff {z : C A (p+1)} : z ∈ rel A K p ↔ d p z ∈ loc A Kᶜ p := Iff.rfl

theorem null_iff {z : C A p} : z ∈ nullRel A K p ↔
    ∃ b : C A (p+1), z - d p b ∈ loc A Kᶜ p := by
  constructor
  · intro h
    obtain ⟨x,hx,y,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨b,by rwa [add_sub_cancel_right]⟩
  · rintro ⟨b,h⟩
    exact Submodule.mem_sup.mpr ⟨_,h,_,⟨b,rfl⟩,sub_add_cancel _ _⟩

theorem off_null {z : C A p} (h : z ∈ loc A Kᶜ p) : z ∈ nullRel A K p :=
  Submodule.mem_sup_left h

theorem d_null (z : C A (p+1)) : d p z ∈ nullRel A K p :=
  Submodule.mem_sup_right ⟨z,rfl⟩

theorem rel_mono (h : K ⊆ L) : rel A L p ≤ rel A K p :=
  Submodule.comap_mono (mono (compl_subset_compl.mpr h))

theorem null_mono (h : K ⊆ L) : nullRel A L p ≤ nullRel A K p :=
  sup_le_sup_right (mono (compl_subset_compl.mpr h)) _

theorem null_rel : nullRel A K (p+1) ≤ rel A K p := by
  intro z hz
  obtain ⟨b,hb⟩ := null_iff.mp hz
  have e := loc_d hb
  rw [map_sub,dd,sub_zero] at e
  exact e

theorem rel_union {z : C A (p+1)} (h : z ∈ rel A K p) (g : z ∈ rel A L p) :
    z ∈ rel A (K ∪ L) p := by
  rw [rel_iff,compl_union]
  exact loc_inter h g

theorem split_off (hK : IsClosed K) (hL : IsClosed L) {z : C A (p+1)}
    (hz : z ∈ loc A (K ∩ L)ᶜ (p+1)) (hd : d p z ∈ loc A Kᶜ p ⊔ loc A Lᶜ p) :
    ∃ u : C A (p+1),∃ v : C A (p+1),z = u + v ∧ d p u ∈ loc A Kᶜ p ∧
      d p v ∈ loc A Lᶜ p ∧ u ∈ nullRel A K (p+1) ∧ v ∈ nullRel A L (p+1) := by
  rw [compl_inter] at hz
  obtain ⟨x,hx,y,hy,b,_,e⟩ := split_chain hK.isOpen_compl hL.isOpen_compl hz hd
  exact ⟨x,y+d (p+1) b,by rw [e,add_assoc],loc_d hx,by rw [map_add,dd,add_zero]; exact loc_d hy,
    off_null hx,Submodule.add_mem _ (off_null hy) (d_null _)⟩

theorem merge (hK : IsClosed K) (hL : IsClosed L) {x y : C A (p+1)}
    (hx : x ∈ rel A K p) (hy : y ∈ rel A L p) (e : x-y ∈ nullRel A (K ∩ L) (p+1)) :
    ∃ z ∈ rel A (K ∪ L) p, z-x ∈ nullRel A K (p+1) ∧ z-y ∈ nullRel A L (p+1) := by
  obtain ⟨b,hb⟩ := null_iff.mp e
  have hh : d p (x-y-d (p+1) b) ∈ loc A Kᶜ p ⊔ loc A Lᶜ p := by
    rw [map_sub,dd,sub_zero,map_sub]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (rel_iff.mp hx))
      (Submodule.mem_sup_right (rel_iff.mp hy))
  obtain ⟨u,v,h,_,_,hu,hv⟩ := split_off hK hL hb hh
  have hs : x-u-y = v+d (p+1) b := by
    rw [← sub_eq_iff_eq_add,show x-u-y-d (p+1) b = (x-y-d (p+1) b) - u by abel,h]
    abel
  have hy' : x-u-y ∈ nullRel A L (p+1) := by
    rw [hs]
    exact Submodule.add_mem _ hv (d_null _)
  refine ⟨x-u,rel_union (Submodule.sub_mem _ hx (null_rel hu)) ?_,?_,hy'⟩
  · have e' := Submodule.add_mem _ (null_rel hy') hy
    rwa [sub_add_cancel] at e'
  · rw [show x-u-x = -u by abel]
    exact Submodule.neg_mem _ hu

/-- Exactness at the upper end of the relative Mayer–Vietoris sequence. -/
theorem null_union (hK : IsClosed K) (hL : IsClosed L)
    (h : rel A (K ∩ L) p ≤ nullRel A (K ∩ L) (p+1)) {z : C A p}
    (hx : z ∈ nullRel A K p) (hy : z ∈ nullRel A L p) :
    z ∈ nullRel A (K ∪ L) p := by
  obtain ⟨x,hx⟩ := null_iff.mp hx
  obtain ⟨y,hy⟩ := null_iff.mp hy
  have hd : d p (x-y) ∈ loc A Kᶜ p ⊔ loc A Lᶜ p := by
    rw [map_sub,show d p x - d p y = (z-d p y)-(z-d p x) by abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hy) (Submodule.mem_sup_left hx)
  have hh : x-y ∈ rel A (K ∩ L) p := by
    rw [rel_iff,compl_inter]
    exact (sup_le (mono subset_union_left) (mono subset_union_right)) hd
  obtain ⟨b,hb⟩ := null_iff.mp (h hh)
  obtain ⟨u,v,e,hu,hv,_,_⟩ := split_off hK hL hb (by rw [map_sub,dd,sub_zero]; exact hd)
  refine null_iff.mpr ⟨x-u,?_⟩
  rw [compl_union]
  apply loc_inter
  · rw [map_sub,sub_sub_eq_add_sub,add_sub_right_comm]
    exact Submodule.add_mem _ hx hu
  · have he : d p (x-u) = d p y + d p v := by
      have he := congrArg (d p) e
      rw [map_sub,dd,sub_zero,map_sub,map_add] at he
      rw [map_sub]
      exact sub_eq_iff_eq_add.mpr (by rw [sub_eq_iff_eq_add.mp he]; abel)
    rw [he,← sub_sub]
    exact Submodule.sub_mem _ hy hv

/-- Excision, retaining the representative and its boundary support. -/
theorem excise (hK : IsClosed K) (hW : IsOpen L) (hs : K ⊆ L) {z : C A (p+1)}
    (hz : z ∈ rel A K p) :
    ∃ w ∈ loc A L (p+1),d p w ∈ loc A (L ∩ Kᶜ) p ∧ z-w ∈ nullRel A K (p+1) := by
  have ht : L ∪ Kᶜ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ K
    · exact Or.inl (hs hx)
    · exact Or.inr hx
  obtain ⟨w,hw,y,hy,b,_,e⟩ := split_chain hW hK.isOpen_compl
    (show z ∈ loc A (L ∪ Kᶜ) (p+1) by rw [ht]; exact loc_all _)
    (Submodule.mem_sup_right (rel_iff.mp hz))
  have he : z-w ∈ nullRel A K (p+1) := by
    rw [e,show w+y+d (p+1) b-w = y+d (p+1) b by abel]
    exact Submodule.add_mem _ (off_null hy) (d_null _)
  refine ⟨w,hw,loc_inter (loc_d hw) ?_,he⟩
  have hv := Submodule.sub_mem _ hz (null_rel he)
  rwa [sub_sub_cancel] at hv

end LocalChains
end ANNS.ChapterIII.IntersectionCup
