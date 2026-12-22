module

public import ANNS.ChapterIII.OkaReducedSpace

/-! # Open parts of reduced analytic spaces and equality by values -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {X Y Z : AnalyticSpace}

open Oka.Stein (Functions)
variable {V : Type} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] {A : Functions V}

/-- Reduction is invertible even when the chosen scalars are not definitionally
the canonical choices of the reduced atlas. -/
theorem reduced_identity (a : Grauert.Atlas A) (c : ℂ →+* Transfer.Coeff A.R ⊤)
    (l : AnalyticChart.Presented (unthick A) c) :
    IsIso (redMap { carrier := V, A := A, atlas := a, R := A.R, T := unthick A, scalars := c, presented := l, coherent := a.coherent }) := by
  have e : c = a.scalars :=
    RingHom.ext (reduce_constant { carrier := V, A := A, atlas := a, R := A.R, T := unthick A, scalars := c, presented := l, coherent := a.coherent })
  subst c
  change IsIso (redMap (ofReduced a))
  rw [show redMap (ofReduced a) = 𝟙 (ofReduced a) from reduced_ext fun _ ↦ rfl]
  infer_instance

theorem open_identity (a : Grauert.Atlas A) (U : Opens V) :
    IsIso (redMap (OpenPart.space (X := ofReduced a) U)) := by
  let := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact reduced_identity (OpenPart.space (X := ofReduced a) U).atlas _
    (OpenPart.space (X := ofReduced a) U).presented

theorem native_identity {R : LocRingSpC} (h : IsComplexSpace R) (r : Reduced R)
    (U : Opens R.space) :
    IsIso (redMap (OpenPart.space (X := reduced h r) U)) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact reduced_identity (OpenPart.space (X := reduced h r) U).atlas _
    (OpenPart.space (X := reduced h r) U).presented

theorem ext_base [IsIso (redMap X)] {f g : X ⟶ Y}
    (e : ∀ x, f.base x = g.base x) : f = g := by
  rw [← cancel_epi (redMap X)]
  exact reduced_ext fun x ↦ e x

theorem iso_base [IsIso (redMap X)] [IsIso (redMap Y)] {f : X ⟶ Y}
    {g : TopCat.of Y ⟶ TopCat.of X} (m : Grauert.Map Y.A X.A g)
    (a : Function.LeftInverse g f.base) (b : Function.RightInverse g f.base) :
    IsIso f := by
  let u := inv (redMap Y) ≫ fromReduced Y.atlas m
  have h (y : Y) : u.base y = g y := by
    have e : (inv (redMap Y)).base y = y :=
      base_apply (IsIso.inv_hom_id (redMap Y)) y
    exact congrArg g e
  exact ⟨u,ext_base (fun x ↦ (h (f.base x)).trans (a x)),
    ext_base (fun y ↦ (congrArg f.base (h y)).trans (b y))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

