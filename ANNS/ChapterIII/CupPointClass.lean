module

public import ANNS.ChapterIII.CupCompactRelative
public import ANNS.ChapterIII.CupLocalTestForms

/-! # Local detection by integration on an open neighbourhood -/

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

variable [T2Space M] [CompactSpace M]

/-- Two relative top cycles at a point satisfy all relations killed by
one integer row. Only this bound, not a generator computation, is needed. -/
theorem row_point (b : A.Pure n) (e : 2*n = p+1) (x : M)
    {z w : C A (p+1)} (hz : z ∈ rel A {x} p) (hw : w ∈ rel A {x} p) :
    ∃ i j : ℤ,∀ r s : ℤ, r*i+s*j=0 → r • z+s • w ∈ nullRel A {x} (p+1) := by
  obtain ⟨a,W,F,hx,ho,hW,hc,_,_,hf,hs⟩ := local_basis b x
  obtain ⟨hK,hsub,hV⟩ := hf _ (hs x hx)
  rw [e] at hV
  obtain ⟨V,he,hv⟩ := hV
  obtain ⟨t,ht,dt,et⟩ := excise hK.isClosed ho hsub hz
  obtain ⟨u,hu,du,eu⟩ := excise hK.isClosed ho hsub hw
  have hrow : OneRow A (W ∩ ({x} : Set M)ᶜ) p := by
    rw [he]
    exact row_cover a V hv
  obtain ⟨i,j,h⟩ := hrow _ dt (reduced_d t) _ du (reduced_d u)
  refine ⟨i,j,?_⟩
  intro r s hrs
  have hd : Bounds (W ∩ ({x} : Set M)ᶜ) (d p (r • t + s • u)) := by
    rw [map_add,map_zsmul,map_zsmul]
    exact h r s hrs
  have hm : r • t + s • u ∈ loc A W (p+1) :=
    Submodule.add_mem _ (loc_zsmul r ht) (loc_zsmul s hu)
  have er : r • (z-t) ∈ nullRel A {x} (p+1) := (nullRel A {x} (p+1)).toAddSubgroup.zsmul_mem et r
  have es : s • (w-u) ∈ nullRel A {x} (p+1) := (nullRel A {x} (p+1)).toAddSubgroup.zsmul_mem eu s
  have h' := Submodule.add_mem _ (Submodule.add_mem _ er es) (fill_relative a hW hc hm hd)
  have lin {G : Type} [AddCommGroup G] (r : ℤ) (x y : G) :
      r • (x-y) = r • x - r • y := smul_sub _ _ _
  rwa [lin,lin,show r • z - r • t + (s • w - s • u) + (r • t + s • u) =
    r • z + s • w by abel] at h'

def periodEv (p : ℕ) (α : ScalarForm A) : C A p →ₗ[ℤ] ℂ :=
  ev ((diagram A).periods p α)

omit [T2Space M] [CompactSpace M] in
theorem period_d (b : A.Pure n) (e : 2*n = p) (α : ScalarForm A) (z : C A (p+1)) :
    periodEv p α (d p z) = 0 := by
  subst p
  have he := ChartedSubdivision.eq_on_cycles z
    (show d (2*n) z = d (2*n) z - 0 by rw [sub_zero])
    (show Z (Space A) ℂ (2*n) from ⟨_,top_periods_closed b α⟩)
  exact he.trans (map_zero (periodEv (2*n) α))

omit [T2Space M] [CompactSpace M] in
theorem period_null (b : A.Pure n) (e : 2*n = p) {U : Set M} {z : C A p}
    (hz : z ∈ nullRel A U p) {α : ScalarForm A} (hh : Hodge.Carried α U) :
    periodEv p α z = 0 := by
  obtain ⟨y,hy⟩ := null_iff.mp hz
  have h : loc A Uᶜ p ≤ (periodEv p α).ker := by
    apply loc_le
    intro s hs
    exact (ev_gen ((diagram A).periods p α) s).trans (periods_avoid hh s hs)
  have he : periodEv p α (z - d p y) = 0 := h hy
  rwa [map_sub,period_d b e,sub_zero] at he

omit [CompactSpace M] in
theorem null_open {x : M} {z : C A p} (hz : z ∈ nullRel A {x} p) :
    ∃ U : Set M,IsOpen U ∧ x ∈ U ∧ z ∈ nullRel A U p := by
  obtain ⟨w,h⟩ := null_iff.mp hz
  obtain ⟨U,ho,hu,he⟩ := enlarge h
  exact ⟨U,ho,hu (mem_singleton x),null_iff.mpr ⟨w,he⟩⟩

omit [T2Space M] [CompactSpace M] in
theorem carried_mono {α : ScalarForm A} {U V : Set M} (h : Hodge.Carried α U)
    (e : U ⊆ V) : Hodge.Carried α V :=
  fun a z hz hu => h a z hz (fun t => hu (e t))

variable [MeasurableSpace M] [BorelSpace M] {b : A.Pure n} (g : Fundamental.Metric b)

def NormalAt (x : M) (z : C A p) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ α : ScalarForm A, Hodge.Carried α U →
    Hodge.integral g α = periodEv p α z

theorem normal_congr (e : 2*n = p) {x : M} {z w : C A p} (h : NormalAt g x z)
    (hw : w-z ∈ nullRel A {x} p) : NormalAt g x w := by
  obtain ⟨U,ho,hx,he⟩ := h
  obtain ⟨V,hv,hy,hn⟩ := null_open hw
  refine ⟨U ∩ V,ho.inter hv,⟨hx,hy⟩,?_⟩
  intro α hα
  have hh := period_null b e hn (carried_mono hα inter_subset_right)
  rw [map_sub,sub_eq_zero] at hh
  exact (he α (carried_mono hα inter_subset_left)).trans hh.symm

theorem normal_relation {x : M} {z w : C A p} (e : 2*n = p)
    (h : NormalAt g x z) (h' : NormalAt g x w) {r s : ℤ}
    (hm : r • z + s • w ∈ nullRel A {x} p) : r+s=0 := by
  obtain ⟨U,ho,hx,he⟩ := h
  obtain ⟨V,hv,hy,hf⟩ := h'
  obtain ⟨W,hw,hz,hn⟩ := null_open hm
  obtain ⟨α,hα,hI⟩ := exists_local_test g ((U ∩ V) ∩ W)
    ((ho.inter hv).inter hw) ⟨x,⟨hx,hy⟩,hz⟩
  have hh := period_null b e hn (carried_mono hα inter_subset_right)
  rw [map_add,map_zsmul,map_zsmul,← he α (carried_mono hα (inter_subset_left.trans inter_subset_left)),
    ← hf α (carried_mono hα (inter_subset_left.trans inter_subset_right)),
    ← add_smul,zsmul_eq_mul] at hh
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hI)

theorem normal_unique {x : M} {z w : C A (p+1)} (e : 2*n = p+1)
    (hz : z ∈ rel A {x} p) (hw : w ∈ rel A {x} p)
    (h : NormalAt g x z) (h' : NormalAt g x w) :
    z-w ∈ nullRel A {x} (p+1) := by
  obtain ⟨i,j,hij⟩ := row_point b e x hz hw
  have he := normal_relation g e h h' (hij j (-i) (by ring))
  have h₁ := hij 1 (-1) (by omega)
  simpa only [one_zsmul,neg_one_zsmul,sub_eq_add_neg] using h₁

end LocalChains
end ANNS.ChapterIII.IntersectionCup
