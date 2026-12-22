module

public import ANNSUeda.ChapterV.NoContact
public import ANNSUeda.ChapterV.BoundaryControl
public import ANNSUeda.Gauge

/-! # ANNS V.4.6(ii). Transverse little-o estimates give an upper bound. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

variable {U K : Set X}

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem Psh.upper (h : Psh U u) : UpperSemicontinuousOn u U :=
  ANNS.ChapterIII.Plurisubharmonic.Plane.upper_iff.mp (PshOn.upper h)

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem Negative.mono {V : Set X} (h : Negative U ψ) (hs : V ⊆ U) : Negative V ψ :=
  ⟨h.1.mono hs,fun _ hx => h.2 _ (hs hx)⟩

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem Strong.mono {V : Set X} (h : Strong U ψ) (hs : V ⊆ U) : Strong V ψ :=
  ⟨h.1.mono hs,fun _ hx => h.2 _ (hs hx)⟩

theorem Negative.outer [NeBot (punctured Z)] (h : Negative U ψ) (hu : Psh U u)
    (hz : IsClosed Z) (hk : IsCompact K) (hi : Z ⊆ interior K) (hh : K \ Z ⊆ U)
    (hp : ∀ x ∈ K \ Z,0 ≤ ψ x) (hd : Diverges Z ψ) (hs : Slower Z u ψ) :
    OuterControl Z K u := by
  apply outer_penalty hz hk hi ((Psh.upper hu).mono hh) (h.1.continuousOn.mono hh) hp hd hs
  intro ε he y hy
  exact h.no_contact hu (mem_of_superset ((isOpen_interior.sdiff hz).mem_nhds hy)
    (fun _ hx => hh ⟨interior_subset hx.1,hx.2⟩)) he

variable [T2Space X]

theorem NegativeEnd.bounded (hn : NegativeEnd Z a) (hc : IsCompact Z)
    (hr : Radius Z r) (ha : 0 < a) (hu : PshGerm Z u) (hs : Slower Z u (power r a))
    [NeBot (punctured Z)] : BoundedAbove Z u := by
  let _ := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  obtain ⟨V,ho,hv,hf⟩ := hu
  obtain ⟨W,ψ,hw,hz,hg,ht⟩ := hn
  have hcmp := (hr.transverse_iff hc ha.le).mp ht
  have hd := hcmp.diverges (hr.scale.diverges ha)
  obtain ⟨G,hop,hZ,hsub,hpos⟩ := shrink hd.positive
    ((ho.inter hw).mem_nhdsSet.mpr (subset_inter hv hz))
  obtain ⟨K,hk,hi,hs'⟩ := exists_compact_between hc hop hZ
  have he : K \ Z ⊆ V \ Z := fun x hx => ⟨(hsub (hs' hx.1)).1,hx.2⟩
  have he' : K \ Z ⊆ W \ Z := fun x hx => ⟨(hsub (hs' hx.1)).2,hx.2⟩
  exact ((hg.mono he').outer (PshOn.mono hf he) hc.isClosed hk hi Subset.rfl
    (fun x hx => (hpos x ⟨hs' hx.1,hx.2⟩).le) hd (hs.compare hcmp.symm)).bounded hi

theorem NegativeEnd.bounded_transverse (hn : NegativeEnd Z a) (hz : ANNS.ChapterIV.SmoothCurve.Smooth Z)
    (hc : IsCompact Z) (hne : Z.Nonempty) (ha : 0 < a) (hu : PshGerm Z u)
    (hs : Below Z a u) : BoundedAbove Z u := by
  let _ := punctured_neBot hne (ANNS.ChapterIV.SmoothCurve.empty hz hc)
  obtain ⟨r,hr⟩ := metric_radius_exists hz hc
  exact hn.bounded hc hr.radius ha hu ((hr.radius.below_iff ha.le).mp hs)

end
end ANNS.ChapterV
