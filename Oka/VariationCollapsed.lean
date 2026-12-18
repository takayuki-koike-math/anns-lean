module

public import Oka.VariationLocus
public import Oka.ConvexDiscrete

/-! Over a smooth curve the nonflat fibres form a locally finite set when the map is proper on the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence ManifoldBase ComplexStalk StalkRing StalkModule Flatness AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))
variable [T2Space X] [T2Space Y] [SecondCountableTopology D]

omit [T2Space X] [T2Space Y] [TopologicalSpace Y] in
theorem finite_of_constant {K : Set X} (l : X → Y) (hK : IsCompact K)
    (h : ∀ x ∈ K, ¬ NonconstantAt l x) : (l '' K).Finite := by
  let V (y : Y) := interior (l ⁻¹' {y})
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨l x,mem_interior_iff_mem_nhds.mpr (not_not.mp (h x hx))⟩)
  apply s.finite_toSet.subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hv⟩ := mem_iUnion₂.mp (hs hx)
  exact (show l x = y from interior_subset hv).symm ▸ hy

omit [T2Space X] [T2Space Y] [SecondCountableTopology D]
    [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y] in
theorem nonflat_fibres :
    {p | ¬ FlatFibre g M p} = f '' {x | ¬ FlatAt g M x} := by
  ext p
  change (¬ ∀ x, f x = p → FlatAt g M x) ↔ ∃ x, ¬ FlatAt g M x ∧ f x = p
  simp only [not_forall, exists_prop, and_comm]

variable (hM : Coherent _ M) (hn : n = 1) (t : ∀ x, TorsionFreeAtSource M x)
variable (hf : ProperSupport (TopCat.ofHom ⟨f,g.continuous⟩) M)
include hM hn t hf

theorem finite_bad_fibres {K : Set U} (hK : IsCompact K) :
    (K ∩ {p | ¬ FlatFibre g M p}).Finite := by
  rw [nonflat_fibres,nonflat_eq g M hM hn t]
  have c := (hf.compact hK).inter_right (clopen_nonconstant g).isOpen.isClosed_compl
  apply (finite_of_constant f c (fun _ h => h.2)).subset
  rintro _ ⟨h, x,⟨s,k⟩,rfl⟩
  exact ⟨x,⟨⟨s,h⟩,k⟩,rfl⟩

theorem discrete_bad_fibres :
    IsClosed {p | ¬ FlatFibre g M p} ∧ _root_.IsDiscrete {p | ¬ FlatFibre g M p} := by
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  apply Convexity.closed_discrete
  intro p
  obtain ⟨K,hK,h⟩ := exists_compact_mem_nhds p
  exact ⟨interior K,isOpen_interior,mem_interior_iff_mem_nhds.mpr h,
    (finite_bad_fibres g M hM hn t hf hK).subset (inter_subset_inter interior_subset (Subset.refl _))⟩
end Oka.Grauert.Variation
