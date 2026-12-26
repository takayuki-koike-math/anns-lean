module

public import ANNSUedaBridge.Koike410PClosure
public import ANNS.ChapterIII.PatchingAtlas

/-! # ANNS V.4.10. Aligning the glued atlas with the topology of the compactification -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

open Patching

variable {M N ι : Type} [TopologicalSpace M] [TopologicalSpace N]

def modelPiece (A : Atlas X) (e : OpenPartialHomeomorph M X) : Piece M where
  model := TopCat.of X
  atlas := A
  e := e.toPartialEquiv
  target := e.open_target

theorem compatible {e : OpenPartialHomeomorph M X} {f : OpenPartialHomeomorph M Y}
    (h : ∀ p ∈ e.target, e.symm p ∈ f.source → A.RegularAt B (f ∘ e.symm) p) :
    (modelPiece A e).Compatible (modelPiece B f) := by
  intro p hp ha
  exact ⟨(e.symm.continuousAt hp).preimage_mem_nhds (f.open_source.mem_nhds ha),h p hp ha⟩

structure Fits (p : Piece M) : Prop where
  source : IsOpen p.e.source
  forward : ContinuousOn p.e p.e.source
  backward : ContinuousOn p.e.symm p.e.target

theorem fits (A : Atlas X) (e : OpenPartialHomeomorph M X) : Fits (modelPiece A e) :=
  ⟨e.open_source,e.continuousOn_toFun,e.continuousOn_invFun⟩

variable (C : Cover M ι)

theorem open_iff_windows (h : ∀ i, Fits (C.patch i)) (s : Set M) :
    IsOpen s ↔ ∀ i, IsOpen ((C.patch i).e.target ∩ (C.patch i).e.symm ⁻¹' s) := by
  constructor
  · intro hs i
    exact (continuousOn_open_iff (C.patch i).target).mp (h i).backward _ hs
  intro hs
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨i,hi⟩ := C.cover z
  have k := (continuousOn_open_iff (h i).source).mp (h i).forward _ (hs i)
  have m : z ∈ (C.patch i).e.source ∩ (C.patch i).e ⁻¹'
       ((C.patch i).e.target ∩ (C.patch i).e.symm ⁻¹' s) :=
    ⟨hi,(C.patch i).e.map_source hi,show (C.patch i).e.symm ((C.patch i).e z) ∈ s by
      rwa [(C.patch i).e.left_inv hi]⟩
  filter_upwards [k.mem_nhds m] with p hp
  exact (C.patch i).e.left_inv hp.1 ▸ (show (C.patch i).e.symm ((C.patch i).e p) ∈ s
    from hp.2.2)

omit [TopologicalSpace M] in
theorem cover_open (s : Set M) :
    IsOpen[C.topology] s ↔ ∀ i, IsOpen ((C.patch i).e.target ∩ (C.patch i).e.symm ⁻¹' s) := by
  let := C.topology
  apply open_iff_windows
  exact fun i =>
    ⟨(C.window i).open_source,(C.window i).continuousOn_toFun,(C.window i).continuousOn_invFun⟩

theorem fits_eq (h : ∀ i, Fits (C.patch i)) : C.topology = ‹TopologicalSpace M› := by
  apply TopologicalSpace.ext
  ext s
  exact (cover_open C s).trans (open_iff_windows C h s).symm

def Adapts (H : Atlas M) (p : Piece M) : Prop :=
  (∀ x ∈ p.e.source, H.RegularAt p.atlas p.e x) ∧
    ∀ y ∈ p.e.target, p.atlas.RegularAt H p.e.symm y

theorem adapted (h : ∀ i, Fits (C.patch i)) :
    ∃ H : Atlas M, ∀ i, Adapts H (C.patch i) := by
  have e := fits_eq C h
  generalize ‹TopologicalSpace M› = top at e ⊢
  subst top
  exact ⟨C.atlas,fun i => ⟨fun _ t => C.forward (i := i) t,fun _ t => C.backward (i := i) t⟩⟩

end Projective

end
end ANNS.ChapterV.Affine
