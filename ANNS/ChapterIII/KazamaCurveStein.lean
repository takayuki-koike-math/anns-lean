module

public import ANNS.ChapterIII.KazamaCurveMorphism
public import ANNS.ChapterIII.KazamaBarrier

/-! # ANNS III.2.198. The two base opens and their disconnected intersection are Stein -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (S : Slice a) {g : ℂ → ℂ}

theorem curve_complex : IsComplexSpace (curveAtlas A).object :=
  example_2_31_i (curve_manifold A)

abbrev piece := (curveAtlas A).object.restrict (area A S)

def coord (v : area A S) : ℂ := (param A S).symm v.val

theorem coord_mem (v : area A S) : coord A S v ∈ S.D :=
  (param A S).map_target v.property

theorem coord_cont : Continuous (coord A S) :=
  continuousOn_iff_continuous_domRestrict.mp (param A S).continuousOn_symm

theorem coord_eq (v : area A S) : q A (coord A S v) = v.val :=
  (param A S).right_inv v.property

theorem coord_inj : Injective (coord A S) := by
  intro v w h
  exact Subtype.ext ((coord_eq A S v).symm.trans ((congrArg (q A) h).trans (coord_eq A S w)))

theorem coord_at (hz : z ∈ S.D) : coord A S ⟨q A z,in_area A S hz⟩ = z :=
  (param A S).left_inv hz

theorem coord_good (h : AnalyticOnNhd ℂ g S.D) :
    ∀ v ∈ area A S,(curveAtlas A).Good (g ∘ (param A S).symm) v := by
  rintro _ ⟨z,hz,rfl⟩
  apply (q_good A _ (S.nz hz)).mpr
  apply (h z hz).congr
  filter_upwards [S.op.eventually_mem hz] with w hw
  exact congrArg g ((param A S).left_inv hw).symm

def formSection (h : AnalyticOnNhd ℂ g S.D) : (curveAtlas A).Ring (area A S) :=
  (curveAtlas A).ofGood _ _ (coord_good A S h)

theorem formSection_at (h : AnalyticOnNhd ℂ g S.D) (hz : z ∈ S.D) :
    (formSection A S h).val ⟨q A z,in_area A S hz⟩ = g z :=
  congrArg g (coord_at A S hz)

theorem global_piece (h : AnalyticOnNhd ℂ g S.D) :
    ∃ b : Sections (piece A S).space ⊤,∀ v : area A S,
      (piece A S).value (U:=⊤) ⟨v,trivial⟩ b = g (coord A S v) := by
  obtain ⟨b,e⟩ := globalize (R:=(curveAtlas A).object) (W:=area A S) (formSection A S h)
  exact ⟨b,fun v => (e v).trans (Atlas.value _ v)⟩

theorem piece_separates : SeparatesPoints (piece A S) := by
  intro v w hv
  obtain ⟨f,e⟩ := global_piece A S (g:=id) (fun _ _ => analyticAt_id)
  exact ⟨f,fun h => hv (coord_inj A S ((e v).symm.trans (h.trans (e w))))⟩

theorem piece_stein : SteinSpace (piece A S) := by
  refine ⟨?_,piece_separates A S⟩
  intro K k
  let H := HolomorphicHull (piece A S) K
  have val (g : ℂ → ℂ) (h : AnalyticOnNhd ℂ g S.D) (r : ℝ)
      (b : ∀ v ∈ K, ‖g (coord A S v)‖ ≤ r) : ∀ v ∈ H, ‖g (coord A S v)‖ ≤ r := by
    obtain ⟨f,e⟩ := global_piece A S h
    intro v hv
    rw [← e v]
    exact hv f r (fun w hw => by rw [e w];exact b _ hw)
  obtain ⟨t,i⟩ := bounded_coordinate (S:=H) (D:=S.D) (coord A S) (coord_cont A S)
    (coord_mem A S) k (val id (fun _ _ => analyticAt_id))
    (fun z hz => val (fun w => (w-z)⁻¹) (fun w hw => (analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr fun e => hz ((show w = z from e) ▸ hw))))
  let L := closure (coord A S '' H)
  let f : L → area A S := fun z => ⟨q A z.val,in_area A S (i z.property)⟩
  have b : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp ((q_cont A).mono (i.trans S.sub))).subtype_mk _
  let _ := isCompact_iff_compactSpace.mp t
  refine (isCompact_range b).of_isClosed_subset
    (hull_isClosed (Contraction.open_complex (curve_complex A) _) K) ?_
  intro v hv
  exact ⟨⟨coord A S v,subset_closure ⟨v,hv,rfl⟩⟩,Subtype.ext (coord_eq A S v)⟩

theorem both_stein : SteinSpace ((curveAtlas A).object.restrict (bothOpen A)) := by
  rw [bothOpen_eq]
  exact piece_stein A _

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
