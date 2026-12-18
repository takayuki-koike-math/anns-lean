module

public import ANNS.ChapterIII.ProjectionDiskFamily
public import ANNS.ChapterIII.PshAtlasMaximum
public import ANNS.ChapterIII.ExceptionalSet

/-! # ANNS III.2.90. Propagation from one point through the connected covering of III.2.43 and then its closure. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

open Parametrization Oka.FiniteMap

variable {Z : Set (H n)} {π₀ : H n → H m} {W : Set (H m)}
    {d : H m → ℂ} {b : ℂ → H m} {q : ℕ}

open ComplexGeometry.Atlas

theorem sheet_peak (P : Parametrized π₀ Z W d q)
    (hu : IsOpen U) (hp : Psh U f) (hi : Z ⊆ U) (hm : ∀ y ∈ Z,f y ≤ f 0)
    {x : H n} (hx : x ∈ overSet π₀ Z (away W d)) (he : f 0 ≤ f x) :
    ∀ y ∈ Z,f y = f 0 := by
  let C := overSet π₀ Z (away W d)
  let A := P.regular.atlas
  let v (p : C) := f p.val
  have hf : (plain n).PshOn f U := fun _ hy ↦ ⟨U,hu,hy,hp⟩
  have hv : A.PshOn v univ :=
    hf.comp (fun z _ ↦ P.regular.inclusion z) (fun z _ ↦ hi z.property.1)
  have hc : IsConnected C := P.connected
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp hc
  have ha : ∀ p ∈ (univ : Set C), v p = f 0 :=
    hv.maximum isOpen_univ isPreconnected_univ (fun p _ ↦ hm _ p.property.1)
      (x := ⟨x,hx⟩) trivial (le_antisymm (hm x hx.1) he)
  intro y hy
  refine le_antisymm (hm y hy) (le_of_not_gt fun hlt ↦ ?_)
  have hl := hp.upper _ (hi hy) _ hlt
  rw [nhdsWithin_eq_nhds.mpr (hu.mem_nhds (hi hy))] at hl
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp (P.dense hy)).and_eventually hl).exists
  exact hz'.ne (ha ⟨z,hz⟩ trivial)

theorem projected_peak (P : Parametrized π₀ Z W d q)
    (hw : W ∈ 𝓝 0) (ha : AnalyticAt ℂ d 0) (hd : ∃ᶠ y in 𝓝 0,d y ≠ 0)
    (hu : IsOpen U) (hp : Psh U f) (hi : Z ⊆ U) (hm : ∀ y ∈ Z,f y ≤ f 0)
    {F : ℕ → H n → ℝ} (hc : ∀ j,ContinuousOn (F j) U)
    (hg : ∀ j,Psh U (Plane.ofReal (F j))) (ht : ∀ y ∈ U,Antitone fun j ↦ F j y)
    (he : EqOn (fun y ↦ ⨅ j,Plane.ofReal (F j) y) f U) :
    ∀ y ∈ Z,f y = f 0 := by
  obtain ⟨K,hk,hm',hs⟩ := disk_family P hw ha hd
  obtain ⟨p,hy,he'⟩ := hk.psh_boundary hu (hm'.mono_right hi) hc hg ht he
  exact sheet_peak P hu hp hi hm (hs hy) he'

end ANNS.ChapterIII.Plurisubharmonic.Maximum
