module

public import ANNSUedaBridge.Koike410PCurveChart
public import ANNSUedaBridge.Koike410PComparison

/-! # ANNS V.4.10. Surface charts covering both the finite locus and infinity -/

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

namespace PlaneModel

variable {M : Type} [TopologicalSpace M] {R : Atlas M}

theorem pull {e : OpenPartialHomeomorph M X} {d : OpenPartialHomeomorph X (ℂ × ℂ)}
    (a : ∀ z ∈ e.source, R.RegularAt A e z)
    (b : ∀ u ∈ e.target, A.RegularAt R e.symm u)
    (k : Admitted A d) : Admitted R (e.trans d) where
  forward _ hz := (k.forward _ hz.2).comp (a _ hz.1)
  backward _ hp := (b _ hp.2).comp (k.backward _ hp.1)

def affineCell (D : Presentation B J L) (i : J) : OpenPartialHomeomorph Y (X × ℂ) where
  toFun y := (D.π y,D.w i y)
  invFun := D.put i
  source := D.π ⁻¹' (D.U i : Set X)
  target := (D.U i : Set X) ×ˢ univ
  map_source' _ h := ⟨h,trivial⟩
  map_target' p hp := show D.π (D.put i p) ∈ D.U i by
    rw [D.proj i p.1 p.2 hp.1];exact hp.1
  left_inv' y hy := D.recover i y hy
  right_inv' p hp := Prod.ext (D.proj _ _ _ hp.1) (D.coord _ _ _ hp.1)
  open_source := (D.U i).isOpen.preimage D.reg.continuous
  open_target := (D.U i).isOpen.prod isOpen_univ
  continuousOn_toFun y h :=
    ((D.reg y).1.prodMk (D.good i y h).continuousAt).continuousWithinAt
  continuousOn_invFun p h := (D.inv i p.1 p.2 h.1).1.continuousWithinAt

theorem finite_cover (b : A.Pure 1) (D : Presentation B J L) : Covered B := by
  intro y
  obtain ⟨i,h⟩ := D.covers (D.π y)
  refine ⟨(affineCell D i).trans (pair b (D.π y)),?_,h,pair_mem b _ _⟩
  exact pull (fun u hu => (D.reg u).pair (line_iff.mpr (D.good i u hu)))
    (fun p hp => D.inv i _ _ hp.1) (pair_admitted b _)

variable [T2Space X] [T2Space Y] [Nonempty Y] (b : A.Pure 1)

def atInfinity (b : A.Pure 1) (D : Presentation B J L) (i : J) (x : X) :=
  (chart D i).trans (pair b x)

theorem admitted_infinity (D : Presentation B J L) (i : J) (x : X) :
    Admitted (atlas D) (atInfinity b D i x) :=
  pull (fun _ h => regular_chart h) (fun _ h => regular_param ((target_iff _).mp h))
    (pair_admitted b x)

omit [Nonempty Y] in
theorem infinity_mem (h : x ∈ D.U i) :
    infinity D x ∈ (atInfinity b D i x).source := by
  refine ⟨(infinity_source _).mpr h,?_⟩
  change chart D i (infinity D x) ∈ (pair b x).source
  rw [chart_infinity h]
  exact pair_mem b x 0

include b in
theorem cover (D : Presentation B J L) : Covered (atlas D) := by
  intro z
  rcases dichotomy D z with ⟨y,rfl⟩|e
  · obtain ⟨d,k,h⟩ := finite_cover b D y
    have hv : Admitted (atlas D) ((finite D).trans d) := by
      apply pull _ _ k
      · intro t ht; exact regular_finite (by rwa [← finite_source])
      · exact fun t _ => affine_regular D t
    refine ⟨_,hv,?_,?_⟩
    · change embed D y ∈ (finite D).source
      rw [finite_source]
      exact mem_range_self _
    · change finite D (embed D y) ∈ d.source
      rwa [finite_embed]
  obtain ⟨i,h⟩ := D.covers (base D z)
  exact ⟨_,admitted_infinity b D i (base D z),e ▸ infinity_mem b h⟩

end PlaneModel

end Projective

end
end ANNS.ChapterV.Affine
