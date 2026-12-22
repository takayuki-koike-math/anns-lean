module

public import ANNS.ChapterIII.KodairaShell
public import ANNS.ChapterIII.NadelCutoff
public import ANNS.ChapterIII.GlobalLeviMatrix

/-! # ANNS III.2.136. Fixed cutoffs and compact families of moving centers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

structure PolePatch (A : Atlas X) (n : ℕ) where
  d : OpenPartialHomeomorph X (H n)
  chart : A.Admits ⟨n,d⟩
  χ : X → ℝ
  smooth : A.RealCOn ∞ χ univ
  compact : HasCompactSupport χ
  inside : tsupport χ ⊆ d.source
  W : Set X
  opened : IsOpen W
  plateau : ∀ y ∈ W,χ y = 1
  K : Set X
  centers : IsCompact K
  within : K ⊆ W

namespace PolePatch

variable (P : PolePatch A n) {α : ℝ} {p y : X} {t : ℂ}


theorem exists_at [T2Space X] [CompactSpace X] (b : A.Pure n) (x : X) :
    ∃ P : PolePatch A n,x ∈ interior P.K := by
  obtain ⟨χ,hχ,hc,hs,he⟩ := cutoff A (U := ⟨_,(b.coord x).open_source⟩) (b.mem x)
  obtain ⟨W,hw,ho,hx⟩ := _root_.mem_nhds_iff.mp he
  obtain ⟨K,hK,hx',h⟩ := exists_compact_subset ho hx
  exact ⟨⟨b.coord x,b.admitted x,χ,hχ,hc,hs,W,ho,fun _ hy => hw hy,K,hK,h⟩,hx'⟩

theorem plateau_in : P.W ⊆ tsupport P.χ := by
  intro z hz
  exact subset_tsupport P.χ (show P.χ z ≠ 0 by rw [P.plateau z hz];exact one_ne_zero)

theorem center_in : P.K ⊆ P.d.source :=
  P.within.trans (P.plateau_in.trans P.inside)

def shell : Set X := tsupport P.χ \ P.W

theorem shell_compact : IsCompact P.shell :=
  P.compact.inter_right P.opened.isClosed_compl

theorem shell_in : P.shell ⊆ P.d.source :=
  fun _ hy => P.inside hy.1

theorem separate {z : H n} (hz : z ∈ P.d '' P.shell) :
    ∀ w ∈ P.d '' P.K,z ≠ w := by
  obtain ⟨y,hy,rfl⟩ := hz
  rintro _ ⟨x,hx,rfl⟩ e
  exact hy.2 ((P.d.injOn (P.shell_in hy) (P.center_in hx) e).symm ▸ P.within hx)
end PolePatch

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
