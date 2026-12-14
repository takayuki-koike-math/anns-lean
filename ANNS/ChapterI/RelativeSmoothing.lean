module

public import ANNS.ChapterI.SmoothingAdvance

/-! # I.8.12. Relative smoothing into arbitrary manifold targets without any embedding theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "C₀" => chartAt F

variable {ι : Type*}
    {f : M → N} {S : Set M} {G : Set (M × N)} {j : ι → ℕ}
    {B : ι → Set M} {n : ℕ} {H : unitInterval × M → N}

variable (b : SmoothBumpCovering ι 𝓘(ℝ,E) M univ) (a : ι → N)

theorem smooth_cover (hs : IsClosed S) (hl : Extends E F f S)
    (hf : Continuous f) (hb : ∀ i,MapsTo f (tsupport (b i)) (C₀ (a i)).source) :
    ∃ g : M → N,∃ hg : ContMDiff J L ∞ g,EqOn g f S ∧
      Nonempty (ContinuousMap.HomotopyRel ⟨f,hf⟩ ⟨g,hg.continuous⟩ S) := by
  let K (i : ι) := tsupport (b i)
  let U (i : ι) := (C₀ (a i)).source
  let G := allowed K U
  have hk : LocallyFinite K := b.locallyFinite.closure
  have ho : IsOpen G := allowed_open hk (fun _ ↦ isClosed_tsupport _) (fun _ ↦
    (C₀ _).open_source)
  have hg (x : M) : (x,f x) ∈ G := fun i h ↦ hb i h
  have : Countable ι := countable hk (fun i ↦ (b i).nonempty_support.mono (subset_tsupport _))
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat ι
  obtain ⟨R,hr,hr'⟩ := ready_sequence (E:=E) (F:=F) (S:=S) (K:=K) (B:=core b)
    (j:=j) hf hg (fun _ _ ↦ advance b a hj hs hl ho (fun _ _ h ↦ h))
  obtain ⟨D,hd⟩ := stabilizes hk R hr'
  have hc := limit_continuous (fun n ↦ (hr n).cont) hd
  have hz (x : M) : D (0,x)=f x := by
    obtain ⟨n,hn⟩ := (hd x).exists
    exact (hn.self_of_nhds 0).trans ((hr n).zero x)
  have ht (t : unitInterval) (x : M) (hx : x ∈ S) : D (t,x)=f x := by
    obtain ⟨n,hn⟩ := (hd x).exists
    exact (hn.self_of_nhds t).trans ((hr n).fixed t x hx)
  have hm : ContMDiff J L ∞ (fun x ↦ D (1,x)) := by
    intro x
    let i := b.ind x (mem_univ x)
    obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (j i)).and (hd x)).exists
    have hi : x ∈ core b i := b.eventuallyEq_one x (mem_univ _)
    apply ((hr n).smooth i hn x hi).congr_of_eventuallyEq
    exact he.mono (fun _ h ↦ h 1)
  exact ⟨_,hm,fun x hx ↦ ht 1 x hx,⟨{toHomotopy := ⟨⟨D,hc⟩,hz,fun _ ↦ rfl⟩,prop' := ht}⟩⟩

/-- Relative Whitney smoothing for any closed set with local ambient extensions.
The homotopy itself fixes the set pointwise. -/
theorem relative (hf : Continuous f) (hs : IsClosed S) (hl : Extends E F f S) :
    ∃ g : M → N,∃ hg : ContMDiff J L ∞ g,EqOn g f S ∧
      Nonempty (ContinuousMap.HomotopyRel ⟨f,hf⟩ ⟨g,hg.continuous⟩ S) := by
  let U (x : M) := f ⁻¹' (C₀ (f x)).source
  have hu (x : M) (_ : x ∈ univ) : U x ∈ 𝓝 x :=
    hf.continuousAt.preimage_mem_nhds ((C₀ _).open_source.mem_nhds (mem_chart_source F _))
  obtain ⟨ι,b,hb⟩ := SmoothBumpCovering.exists_isSubordinate J isClosed_univ hu
  exact smooth_cover b (f ∘ b.c) hs hl hf hb

end ANNS.RelativeSmoothing
