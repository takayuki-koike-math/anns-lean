module

public import ANNS.ChapterIII.PshHolomorphicPull
public import ANNS.ChapterIII.PluriharmonicWindows

/-! # ANNS III.2.83. Plurisubharmonic germs on atlases of varying dimensions. Checking one chart near each point suffices. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

def PshIn (a : Chart X) (u : X → WithBot ℝ) (x : X) : Prop :=
  ∃ D : Set (H a.dim), IsOpen D ∧ a.e x ∈ D ∧ Psh D (u ∘ a.e.symm)

def PshAt (A : Atlas X) (u : X → WithBot ℝ) (x : X) : Prop := PshIn (A.chart x) u x

def PshOn (A : Atlas X) (u : X → WithBot ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U,A.PshAt u x

theorem PshIn.comp (hv : PshIn b v (F x)) (hf : Chart.RegularAt a b F x)
    (ha : x ∈ a.e.source) (hb : F x ∈ b.e.source) : PshIn a (v ∘ F) x := by
  obtain ⟨D,ho,hx,hp⟩ := hv
  have hd : Chart.coord a b F (a.e x) ∈ D := by rwa [Chart.coord_at ha]
  have h : ∀ᶠ z in 𝓝 (a.e x),AnalyticAt ℂ (Chart.coord a b F) z ∧
      Chart.coord a b F z ∈ D ∧ b.e.symm (Chart.coord a b F z) = F (a.e.symm z) :=
    hf.2.eventually_analyticAt.and ((hf.2.continuousAt.eventually (ho.eventually_mem hd)).and
      ((a.e.tendsto_symm ha).eventually (hf.1.eventually (b.e.eventually_left_inverse hb))))
  obtain ⟨W,hW,hwo,hx'⟩ := _root_.mem_nhds_iff.mp h
  refine ⟨W,hwo,hx',?_⟩
  exact (proposition_2_83 hp ho hwo (F := Chart.coord a b F)
    (fun _ hz ↦ (hW hz).1) (fun _ hz ↦ (hW hz).2.1)).congr hwo
      (fun _ hz ↦ congrArg v (hW hz).2.2)

theorem PshAt.comp (hv : B.PshAt v (F x)) (hf : A.RegularAt B F x) : A.PshAt (v ∘ F) x :=
  PshIn.comp hv hf (A.mem _) (B.mem _)

theorem PshOn.comp {W : Set Y} (hv : B.PshOn v W) (hf : ∀ x ∈ U,A.RegularAt B F x)
    (hm : MapsTo F U W) : A.PshOn (v ∘ F) U :=
  fun x hx ↦ (hv _ (hm hx)).comp (hf x hx)

theorem psh_iff (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.PshAt u x ↔ PshIn a u x :=
  ⟨fun h ↦ PshIn.comp h (ha x hx).2 hx (A.mem x),fun h ↦ h.comp (ha x hx).1 (A.mem x) hx⟩

theorem psh_coords (ha : A.Admits a) (h : A.PshOn u U) :
    Psh (coordsOn a U) (u ∘ a.e.symm) := by
  apply locality
  intro z hz
  have he := (psh_iff ha (a.e.map_target hz.1)).mp (h _ hz.2)
  unfold PshIn at he
  rwa [a.e.right_inv hz.1] at he

theorem psh_cover (ho : IsOpen U) :
    A.PshOn u U ↔ ∀ x ∈ U,∃ a : Chart X,A.Admits a ∧ x ∈ a.e.source ∧
      Psh (coordsOn a U) (u ∘ a.e.symm) := by
  refine ⟨fun h x _ ↦ ⟨_,A.admits_chart x,A.mem x,psh_coords (A.admits_chart x) h⟩,?_⟩
  intro h x hx
  obtain ⟨a,ha,hs,hp⟩ := h x hx
  exact (psh_iff ha hs).mpr ⟨_,open_coords _ ho,mem_coords hs hx,hp⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
