module

public import ANNS.ChapterIII.AxisLelongPoincare
public import ANNS.ChapterIII.ScaledPotential

/-! # ANNS III.2.101. A product with a proper parametrized cycle is characterized by the pullback and actual integration on forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

open PotentialCurrent Hypersurface OneOne Plurisubharmonic.Representation

namespace ProperParam

variable (h : ProperParam F W Ω)

/-- T, R are given in local coefficient notation and S acts on actual forms.
R is integration over the parametrized image, including the multiplicity of F. -/
structure IsProduct (T R S : Field (Current Ω) n) : Prop where
  cycle : ∀ η : Field (Test Ω) n,(2:ℂ)^n * action Ω R η = h.value (fun _ ↦ 1) η
  pull : ∃ V : Field (Current W) p,Pull F T V ∧
    ∀ η : Field (Test Ω) n,action Ω S η = (2:ℂ)^p * action W V (h.pullTest η)

variable {h} {T R S S' : Field (Current Ω) n}

theorem IsProduct.unique (hs : h.IsProduct T R S) (ht : h.IsProduct T R S') : S = S' := by
  obtain ⟨V,hv,he⟩ := hs.pull
  obtain ⟨V',hv',he'⟩ := ht.pull
  apply action_ext
  intro φ w
  rw [he,he',hv.unique hv']

theorem IsProduct.local_wedge (hs : h.IsProduct T R S)
    (hu : HasPotential T u) {B : Set (H n)} (hc : IsCompact B) (hi : B ⊆ Ω)
    (hd : (U : Set (H n)) ⊆ B) :
    ∃ ha : (h.family hc hi).Admissible u,
      restrict (hd.trans hi) S = (h.family hc hi).wedge U ha := by
  obtain ⟨V,hv,he⟩ := hs.pull
  obtain ⟨hp,rfl⟩ := hv.potential hu
  refine ⟨h.admissible hc hi hp,action_ext ?_⟩
  intro φ w
  rw [restrict_action,he,h.compact_wedge hc hi hd hp]

end ProperParam

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
