module

public import Oka.SphereCharts
public import Oka.FiniteModelAtlas
public import Oka.SteinIntersections

/-! The two affine opens are Stein for the intrinsic sheaf of holomorphic functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf


abbrev whole : Opens P := ⊤
abbrev Sphere := ↥whole
abbrev O := manifold ℂ whole

scoped instance compact : CompactSpace Sphere :=
  isCompact_iff_compactSpace.mp (show IsCompact (whole : Set P) from isCompact_univ)

theorem sphere_embeddings : LocalEmbeddings O := finite_model_embeddings ℂ whole
theorem sphere_atlas : Atlas O := finite_model_atlas ℂ whole

def V (b : Bool) : Opens Sphere :=
  ⟨Subtype.val ⁻¹' range (param b),(param_open b).isOpen_range.preimage continuous_subtypeVal⟩

def phi (b : Bool) (z : ℂ) : Sphere := ⟨param b z,trivial⟩
theorem phi_open (b : Bool) : Topology.IsOpenEmbedding (phi b) :=
  (whole.isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _).mp (param_open b)
@[simp] theorem phi_mem (b : Bool) (z : ℂ) : phi b z ∈ V b := mem_range_self z
theorem mem_iff (b : Bool) (x : Sphere) : x ∈ V b ↔ ∃ z, phi b z = x := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Subtype.ext hz⟩
  · rintro ⟨z,rfl⟩
    exact phi_mem b z

theorem overlap (b : Bool) (z : ℂ) : phi b z ∈ V (!b) ↔ z ≠ 0 := by
  constructor
  · exact fun h hz => missing b (hz ▸ h : phi b 0 ∈ V (!b))
  · exact fun h => ⟨z⁻¹,flip_param b z h⟩

theorem chart_center (b : Bool) : chartAt ℂ (param b 0) = (patch b).symm := by
  cases b
  · rfl
  · rw [param_true_zero]; rfl

theorem chart_source (b : Bool) (x : Sphere) (h : x ∈ V b) :
    x.val ∈ (chartAt ℂ (param b 0)).source := by
  rw [chart_center]
  change x.val ∈ (patch b).target
  rwa [patch_target]

def coord (b : Bool) (x : V b) := (patch b).symm x.val.val
theorem presents (b : Bool) : Presentation (onOpen O (V b)) (coord b) := by
  have h := chart_presentation ℂ (param b 0) whole (V b) (chart_source b)
  rw [chart_center] at h
  exact h

@[simp] theorem coord_phi (b : Bool) (z : ℂ) :
    coord b ⟨phi b z,phi_mem b z⟩ = z := read_param b z

theorem phi_coord (b : Bool) (x : V b) : phi b (coord b x) = x.val := by
  apply Subtype.ext
  exact (patch b).right_inv (by rw [patch_target]; exact x.property)

theorem affine_stein (b : Bool) : SteinOpen O (V b) := by
  have hu : range (coord b) = univ := Set.eq_univ_of_forall fun z =>
    ⟨⟨phi b z,phi_mem b z⟩,coord_phi b z⟩
  exact (presents b).closed_stein ⟨(presents b).embedding,by rw [hu]; exact isClosed_univ⟩

theorem affine_cover : V false ⊔ V true = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨b,hb⟩ := mem_iUnion.mp (cover.symm ▸ mem_univ x.val :
    x.val ∈ ⋃ b, range (param b))
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

theorem overlap_stein : SteinOpen O (V false ⊓ V true) :=
  (affine_stein false).inter (affine_stein true)

end Oka.Grauert.ProjectiveLine
