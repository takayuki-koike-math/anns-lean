module

public import ANNS.ChapterIII.ChernRepresentative
public import ANNS.ChapterIII.RealScalarDoubleLemma
public import ANNS.ChapterIII.RealPullDifferential

/-! # ANNS III.2.131. Vanishing in real sheaf cohomology gives a global smooth real primitive -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Smooth

variable {b : A.Pure n} (g : Fundamental.Metric b)
set_option maxRecDepth 6800
open Bidegree.WithFrame.Connection


namespace Flatness
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 290000

variable [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1} (h : L.Metric)


open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

theorem chern_exact [T2Space X] [ParacompactSpace X] (hc : realC1 (X := TopCat.of X) L = 0) :
    ∃ v : L.RealForms ⊤ 1, L.realD ⊤ 1 v = h.chernReal ⊤ := by
  have e := Metric.realC1_representative (X := TopCat.of X) h
  rw [hc,map_zero] at e
  obtain ⟨v,hv⟩ := (L.dr_equal_iff (U := ⊤) (k := 1) (h.chernCocycle ⊤) 0).mp
    (e.symm.trans (map_zero _).symm)
  rw [sub_zero] at hv
  exact ⟨v,congrArg Subtype.val hv⟩

def transfer (L : Presentation A V 1) (k : ℕ) :
    L.RealForms ⊤ k →ₗ[ℝ] (line A).RealForms ⊤ k :=
  pullReal (F := 𝟙 (TopCat.of X)) L (line A) (Atlas.identity A) ⊤ k

theorem transfer_d (v : L.RealForms ⊤ k) :
    transfer L (k+1) (L.realD ⊤ k v) = (line A).realD ⊤ k (transfer L k v) :=
  pullReal_d (F := 𝟙 (TopCat.of X)) L (line A) (Atlas.identity A) v

theorem transfer_typed (a : (line A).Display) :
    (transfer L 2 (h.chernReal ⊤)).val ⟨a,le_top⟩ ∈ forms (Scalar a.domain) a.dim 1 1 := by
  apply Bidegree.type_of_evaluate
  intro z hz
  have ha := a.from_domain hz
  obtain ⟨b,hb⟩ := L.displays_cover (a.e.symm z)
  have e := pullReal_at (F := 𝟙 (TopCat.of X)) L (line A) (Atlas.identity A)
    (h.chernReal ⊤) a b ha hb (show a.e.symm z ∈ (⊤ : Opens X) from trivial)
  have t := (real_read (transfer L 2 (h.chernReal ⊤)) a le_top ha).symm.trans e
  rw [a.e.right_inv hz.1] at t
  rw [t]
  change ofType 1 1 (Bidegree.back _ (realAt (h.chernReal ⊤) b (a.e.symm z)))
  rw [real_read _ b le_top hb]
  exact back_type _ (evaluate_type (Submodule.smul_mem _ chernScale (h.lineTheta_type b)) (b.to_domain hb))

def sameChart (a : L.Display) : (line A).Display where
  chart := a.chart
  admitted := a.admitted
  T := ⊤
  frame := (line A).localFrame ()
  base := a.base
  source := a.source
  valid := le_top

theorem transfer_read (a : L.Display) (v : L.RealForms ⊤ k) :
    (transfer L k v).val ⟨sameChart a,le_top⟩ = v.val ⟨a,le_top⟩ := by
  apply Bidegree.evaluate_ext (U := a.domain)
  intro z hz
  have ha := a.from_domain hz
  have e := pullReal_at (F := 𝟙 (TopCat.of X)) L (line A) (Atlas.identity A) v
    (sameChart a) a ha ha (show a.e.symm z ∈ (⊤ : Opens X) from trivial)
  have t := (real_read (transfer L k v) (sameChart a) le_top
    (show a.e.symm z ∈ (sameChart a).base from ha)).symm.trans e
  change Bidegree.evaluate a.domain (a.e (a.e.symm z)) ((transfer L k v).val ⟨sameChart a,le_top⟩) =
    Bidegree.back (Jacobian.hol (a.coords a) (a.e (a.e.symm z))) (realAt v a (a.e.symm z)) at t
  rw [a.coords_self ha,back_one,real_read _ a le_top ha,a.e.right_inv hz.1] at t
  exact t

end Flatness

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
