module

public import Oka.SmallKernel

/-! An additive Cousin splitting with two finite systems of generators. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


variable {A B : Set V} {I J : Type} [Fintype I] [Fintype J]

/-- With generators a and b and relations b = aM, a = bN near the seam,
these two scalar identities imply bF = aG - bH as germs of sections.
No independence of the generators is used. -/
def MatrixSplits (A B : Set V) := ∀ {I J : Type} [Fintype I] [Fintype J],
  ∀ (M : I → J → V → ℂ) (N : J → I → V → ℂ) (F : J → V → ℂ),
    (∀ i j, AnalyticOnNhd ℂ (M i j) (A ∩ B)) →
    (∀ j i, AnalyticOnNhd ℂ (N j i) (A ∩ B)) → Hol (A ∩ B) F →
    ∃ (G : I → V → ℂ) (H : J → V → ℂ) (w : I → V → ℂ) (v : J → V → ℂ),
      Hol A G ∧ Hol B H ∧ Hol (A ∩ B) w ∧ Hol (A ∩ B) v ∧
      ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 x,
        (∀ i, G i y = w i y + ∑ j, M i j y * v j y) ∧
        (∀ j, F j y + H j y = v j y + ∑ i, N j i y * w i y)

theorem SlicePair.matrix (hs : SlicePair A B) (ha : IsCompact A) (hb : IsCompact B)
    (hc : Convex ℝ (A ∪ B)) : MatrixSplits A B := by
  intro I J _ _ M N F hm hn hf
  let U := {x | (∀ i j, AnalyticAt ℂ (M i j) x) ∧
    (∀ j i, AnalyticAt ℂ (N j i) x) ∧ ∀ j, AnalyticAt ℂ (F j) x}
  have hi : A ∩ B ⊆ U := fun x hx =>
    ⟨fun i j => hm i j x hx,fun j i => hn j i x hx,fun j => hf j x hx⟩
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Eventually.and (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hx.1 i j).eventually_analyticAt) (Eventually.and
      (eventually_all.mpr fun j => eventually_all.mpr fun i => (hx.2.1 j i).eventually_analyticAt)
      (eventually_all.mpr fun j => (hx.2.2 j).eventually_analyticAt))
  obtain ⟨P,hz,h⟩ := hs U ho hi
  obtain ⟨L,hl,hlc,hal,hlu,hp,ht⟩ := h.compact_stage (ha.union hb) hc hz
  obtain ⟨W,k,b,hw,hW,hw',hstable,hM,hb',hk,eq⟩ :=
    P.absorb (M := M) (N := N) (F := F) hp hl hlc ht ha hal
      (fun i j _ hx => (hlu hx).1 i j)
      (fun j i _ hx => (hlu hx).2.1 j i) (fun j _ hx => (hlu hx).2.2 j)
  let G := fun i x => ∑ j, (P.up (M i j * b j) x - P.integrate (k i j) (b j) x)
  let H := fun j => P.dn (b j)
  let w := fun i x => ∑ j, P.integrate (P.kernel (M i j) - k i j) (b j) x
  let v := fun j x => b j x + H j x
  have hwk (i : I) (j : J) (x : V) (hx : x ∈ A) :
      AnalyticAt ℂ (P.integrate (k i j) (b j)) x :=
    P.int_hol (hk i j x hx) (fun t ht => hb' j _ (hw'.strip x (.inl hx) t ht))
  have ha' : Hol A G := by
    intro i x hx
    apply Second.analytic_sum _ (fun j x => P.up (M i j * b j) x - P.integrate (k i j) (b j) x)
    intro j _
    refine AnalyticAt.sub (P.up_hol ?_ (hw'.plus x hx) ?_) (hwk i j x hx)
    · exact fun t ht => (hM i j _ (hw'.strip x (.inl hx) t ht)).mul
        (hb' j _ (hw'.strip x (.inl hx) t ht))
    · intro h0
      have h' : x ∈ A ∩ B := ⟨hx,hw'.edgeA x hx h0⟩
      exact ⟨(hM i j x (hW h')).mul (hb' j x (hW h')),hw'.between x h'⟩
  have hh : Hol B H := by
    intro j x hx
    apply P.dn_hol (fun t ht => hb' j _ (hw'.strip x (.inr hx) t ht)) (hw'.minus x hx)
    intro h0
    have h' : x ∈ A ∩ B := ⟨hw'.edgeB x hx h0,hx⟩
    exact ⟨hb' j x (hW h'),hw'.between x h'⟩
  have hc' (i : I) (j : J) (x : V) (hx : x ∈ W) (t : ℝ) (ht : t ∈ P.J) :=
    P.kernel_hol (hM i j x hx) (t := (t : ℂ)) (hM i j _ (hstable x hx t ht))
  refine ⟨G,H,w,v,ha',hh,?_,fun j x hx => (hb' j x (hW hx)).add (hh j x hx.2),?_⟩
  · intro i x hx
    apply Second.analytic_sum _ (fun j => P.integrate (P.kernel (M i j) - k i j) (b j))
    exact fun j _ => P.int_hol (fun t ht => (hc' i j x (hW hx) t ht).sub (hk i j x hx.1 t ht))
      (fun t ht => hb' j _ (hstable _ (hW hx) t ht))
  · intro x hx
    have hkk : ∀ᶠ y in 𝓝 x, ∀ i j, ∀ t ∈ P.J, AnalyticAt ℂ (k i j) (y,(t:ℂ)) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      apply tube isCompact_Icc
      intro t ht
      exact (continuous_fst.prodMk (continuous_ofReal.comp continuous_snd)).continuousAt.tendsto.eventually
        (hk i j x hx.1 t ht).eventually_analyticAt
    filter_upwards [hw.mem_nhds (hW hx),hkk] with y hy hl'
    constructor
    · intro i
      dsimp only [G,w,v,H]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have he := P.comm (hM i j y hy) (hb' j y hy)
        (fun t ht => hM i j _ (hstable _ hy t ht)) (fun t ht => hb' j _ (hstable _ hy t ht))
      rw [← P.int_sub (hc' i j y hy) (hl' i j) (fun t ht => hb' j _ (hstable _ hy t ht)),
        sub_eq_iff_eq_add.mp he,mul_add]
      abel
    · intro j
      rw [← eq j y hy]
      dsimp only [PathData.op,v,w]
      abel

end Oka.Cartan
