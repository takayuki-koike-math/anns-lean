module

public import ANNS.ChapterIII.RepresentativesChart
public import ANNS.ChapterIII.QuotientByLifts

/-! # ANNS III.2.36. Closed subspaces of complex spaces, with no reducedness hypothesis -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

open ClosedChart IteratedQuotient

theorem DefiningIdeal.iteratedChart (J : DefiningIdeal R) (h : IsComplexSpace R)
    (hj : LocallyFinitelyGenerated J.asModule) (p : J.base) : QuotientModeledAt J.object p := by
  obtain ⟨U,hp,m,s,hs⟩ := hj p.val
  obtain ⟨d,Ω,n,g,b,hi,hq,hb,f,hf⟩ :=
    IteratedQuotient.presentation h (U := U) (fun i ↦ (s i).val) p.val hp
  let A := equations (R := model Ω) g
  let K := modelIdeal J b hb s
  let t : Fin m → Sections A.object.space ⊤ := fun i ↦ ClosedChart.pull b hb (s i).val
  let e : subset J b ≅ K.object := ClosedChart.iso J K b (matching J b hb s hs)
  let e' := byLifts (R := model Ω) g f K t rfl hf
  exact ⟨window J b,hq,d,Ω,joint (R := model Ω) g f,
    joint_coherent (R := model Ω) g f (Atlas.domain Ω).coherent,⟨e ≪≫ e'⟩⟩

theorem DefiningIdeal.closed_space (J : DefiningIdeal R) (h : IsComplexSpace R)
    (hj : LocallyFinitelyGenerated J.asModule) : IsComplexSpace J.object := by
  let := h.hausdorff
  let := h.countable
  exact ⟨inferInstanceAs (T2Space J.support),inferInstanceAs (SecondCountableTopology J.support),
    J.iteratedChart h hj⟩

theorem proposition_2_36_ii (h : IsComplexSpace R) (J : DefiningIdeal R) (hj : J.IsCoherent) :
    IsComplexSpace J.object ∧ CoherentRing (structureSheaf J.object) ∧
      Topology.IsClosedEmbedding J.inclusionMap.val.base ∧
      Set.range J.inclusionMap.val.base = J.support :=
  let hj' := J.closed_space h hj.1
  ⟨hj',hj'.coherent,J.inclusion_closed,J.inclusion_range⟩

theorem proposition_2_36 (h : IsComplexSpace R) :
    CoherentRing (structureSheaf R) ∧
    ∀ J : DefiningIdeal R, J.IsCoherent → IsComplexSpace J.object :=
  ⟨h.coherent,fun J hj ↦ (proposition_2_36_ii h J hj).1⟩

end ANNS.ChapterIII.ComplexGeometry
