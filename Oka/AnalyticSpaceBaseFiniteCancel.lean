module

public import Oka.AnalyticSpaceBaseFinite
public import Oka.AnalyticSpaceBasePasting
public import Oka.FibreStalkFaithful

/-! A finite outer map does not affect the mono, epi or isomorphism tests for zero-th base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z P P' : AnalyticSpace}
variable {j : W ⟶ X} {a : W ⟶ P'} {q : X ⟶ P} {r : P' ⟶ P}
variable {b : P' ⟶ Z} {d : P ⟶ Y} {k : Z ⟶ Y}
variable (s : IsPullback j a q r) (t : IsPullback r b d k)
variable (M : SheafOfModules.{0} X.R)
variable (h : IsProperMap d.base) (e : FiniteOver d.base)
variable (m : Coherent P.R (push q.lift.σ M))
include h e m

theorem pasted_mono :
    Mono (change (s.paste_vert t) 0 M) ↔ Mono (change s 0 M) := by
  have ha := finite_ordinary t (push q.lift.σ M) h e m
  rw [← ordinary_mono,← ordinary_mono,ordinary_paste s t M,mono_comp_iff_of_isIso]
  exact FibreStalk.push_mono b.lift.σ Z.scalars P'.scalars (RingHom.ext b.constants)
    (finite_over t h e) _

theorem pasted_epi :
    Epi (change (s.paste_vert t) 0 M) ↔ Epi (change s 0 M) := by
  have ha := finite_ordinary t (push q.lift.σ M) h e m
  rw [← ordinary_epi,← ordinary_epi,ordinary_paste s t M]
  refine (epi_comp_iff_of_epi (ordinary t (push q.lift.σ M))
    ((direct b.lift.σ).map (ordinary s M))).trans ?_
  exact FibreStalk.push_epi b.lift.σ Z.scalars P'.scalars (RingHom.ext b.constants)
    (finite_over t h e) _

theorem pasted_iso :
    IsIso (change (s.paste_vert t) 0 M) ↔ IsIso (change s 0 M) := by
  have ha := finite_ordinary t (push q.lift.σ M) h e m
  rw [← ordinary_iso,← ordinary_iso,ordinary_paste s t M,isIso_comp_left_iff]
  exact FibreStalk.push_iso b.lift.σ Z.scalars P'.scalars (RingHom.ext b.constants)
    (finite_over t h e) _
end BaseChange
end Oka.Grauert.AnalyticSpace
