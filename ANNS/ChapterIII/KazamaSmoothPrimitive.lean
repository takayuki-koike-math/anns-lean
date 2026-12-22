module

public import ANNS.ChapterIII.KazamaOpenVanishing
public import ANNS.ChapterIII.VanishingGluingForms

/-! # ANNS III.2.203. First cohomology on an open set and smooth Dolbeault primitives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ANNS.ChapterII.LocalDeRham
open scoped Bundle ContDiff Manifold Topology
attribute [local instance] has_ext

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {U T W : Opens X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable (P : Presentation A V r)

open ScalarForms ScalarForms.FirstVanishing
variable {s : ℕ} {L : X → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (Bundle.TotalSpace (H s) L)]
variable {P} {Q : Presentation A L s}

theorem solve_open (C : P.Encoding Q p) (h : Subsingleton (Along.ambient (sectionsAb Q) U 1))
    (v : P.Form U p 1) (hv : P.dbar U p 1 v = 0) : ∃ u, P.dbar U p 0 u = v := by
  refine lift_on_open (intoSmooth C) ((forgetLin X).map (P.dolbeault p 0)) ?_ ?_ h v ?_
  · ext D w
    exact (C.sections D.unop w).property
  · intro D w hw
    exact ⟨_,congrArg Subtype.val ((C.sections D).apply_symm_apply ⟨w,hw⟩)⟩
  intro x
  obtain ⟨D,hx,i,t⟩ := P.lemma_2_114_smooth x.property
  exact ⟨D,hx,i,t v hv⟩

theorem solve_scalar (h : Subsingleton (Along.ambient (holoSheaf A) U 1))
    (v : (line A).Form U 0 1) (hv : (line A).dbar U 0 1 v = 0) :
    ∃ u : (line A).Form U 0 0, (line A).dbar U 0 0 u = v :=
  solve_open (line A).functionEncoding h v hv

end ANNS.ChapterIII.Kazama.Potentials
