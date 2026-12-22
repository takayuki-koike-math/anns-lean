module

public import ANNS.ChapterIII.DiskOrderedFiber

/-! # ANNS III.2.88. Holomorphic enumeration off the branch locus and plurisubharmonicity of the trace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
namespace Piece
variable {P : Piece n} {y : P.Base}

theorem sections (hy : y ∈ P.regular) :
    ∃ s : Fin P.q → P.Base → H n, (∀ i, AnalyticAt ℂ (s i) y) ∧
      ∀ᶠ w in 𝓝 y, w ∈ P.regular ∧ Injective (fun i => s i w) ∧
        ∀ i, s i w ∈ P.fiber w := by
  obtain ⟨f,hi,hf⟩ := enumerate hy
  have he (i : Fin P.q) :
      ∃ g : P.Base → H n, AnalyticAt ℂ g y ∧ g y = f i ∧
        ∀ᶠ z in 𝓝 y, g z ∈ P.fiber z := by
    obtain ⟨_,g,hg,hg',hm,_⟩ := P.data.sheet y hy _ (hf i)
    rw [(hf i).2] at hg hg' hm
    exact ⟨g,hg,hg',hm⟩
  choose s hs he hm using he
  have hk (i j : Fin P.q) : ∀ᶠ w in 𝓝 y, s i w = s j w → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hn : s i y ≠ s j y := by rw [he,he]; exact hi.ne hij
    exact (((hs i).continuousAt.sub (hs j).continuousAt).eventually_ne
      (sub_ne_zero.mpr hn)).mono fun _ h h' => (h (sub_eq_zero.mpr h')).elim
  refine ⟨s,hs,?_⟩
  filter_upwards [P.regular_open.eventually_mem hy,eventually_all.mpr hm,
    eventually_all.mpr (fun i => eventually_all.mpr (hk i))] with w hw hw' h
  exact ⟨hw,fun i j => h i j,hw'⟩

variable {D : Set P.Base}

theorem regular_trace (hu : Tests U u) (ho : IsOpen D)
    (hr : D ⊆ P.regular) (hi : ∀ z ∈ D, P.fiber z ⊆ U) :
    Psh D (Plane.ofReal (P.trace u)) := by
  apply locality
  intro y hy
  obtain ⟨s,hs,he⟩ := sections (hr hy)
  have hm (i : Fin P.q) : ∀ᶠ w in 𝓝 y, s i w ∈ U := by
    filter_upwards [ho.eventually_mem hy,he] with z hz he'
    exact hi z hz (he'.2.2 i)
  obtain ⟨A,ha,hx,hg⟩ := hu.sum_germ hs hm
  obtain ⟨V,hv,hvo,hyv⟩ := _root_.mem_nhds_iff.mp (he.and (ha.eventually_mem hx))
  refine ⟨V,hvo,hyv,(hg.mono (fun _ h => (hv h).2)).congr hvo ?_⟩
  intro z hz
  obtain ⟨hr',hi',hm'⟩ := (hv hz).1
  exact congrArg (fun a : ℝ => (a : WithBot ℝ))
    (trace_of_list (u := u) hr' hi' hm').symm

theorem trace_le (hy : y ∈ P.regular) (hu : ∀ z ∈ P.fiber y, u z ≤ c) :
    P.trace u y ≤ P.q * c := by
  obtain ⟨f,hf,hm⟩ := enumerate hy
  rw [trace_of_list hy hf hm]
  simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hu _ (hm i))

theorem trace_le_at (hy : y ∈ P.regular) (hu : ∀ z ∈ P.fiber y, u z ≤ c)
    (hx : x ∈ P.fiber y) : P.trace u y ≤ (P.q - 1 : ℝ) * c + u x := by
  have h : x ∈ P.nodes y := (mem_nodes hy.1 x).mpr hx
  have he : ∑ z ∈ (P.nodes y).erase x, u z ≤ ∑ _z ∈ (P.nodes y).erase x, c :=
    Finset.sum_le_sum fun z hz => hu z ((mem_nodes hy.1 _).mp (Finset.mem_of_mem_erase hz))
  rw [Finset.sum_const,Finset.card_erase_of_mem h,card_nodes hy,nsmul_eq_mul,
    Nat.cast_sub P.pos,Nat.cast_one] at he
  rw [trace,← Finset.sum_erase_add _ _ h]
  exact add_le_add_left he _

end Piece

end ANNS.ChapterIII.DiskExtension

