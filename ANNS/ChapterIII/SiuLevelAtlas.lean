module

public import ANNS.ChapterIII.SiuEuclideanLocus
public import ANNS.ChapterIII.LelongNowhereDense

/-! # ANNS III.2.103. From local psh potentials to the analytic levels of the atlas current, with the factor 2π. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter Function
open scoped Topology Manifold ContDiff Classical ENNReal 
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.ChapterIII.Plurisubharmonic LelongNumber
open MeasureTheory WeightedIntegral
open ComplexGeometry.Multiplier ComplexGeometry.HodgeVolume
open ComplexGeometry.AnalyticGeometry
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n k : ℕ}
    {D : Opens (H n)} {u : H n → WithBot ℝ} {φ : H n → EReal}
    {c : ℝ} {x : H n}
open Atlas Atlas.Potential
variable {p q : X} {W : Opens X} {w : X → WithBot ℝ} {T : Global A} {a : Chart X}

/-- Pull back a finite local system of equations along a map regular at
the given point. Neither the chart nor the map needs to be global. -/
theorem local_equations {Y : Type} [TopologicalSpace Y] {B : Atlas Y}
    {F : X → Y} {S : Set X} {Q : Set Y} (h : B.AnalyticSubset Q)
    (hf : A.RegularAt B F p) (he : ∀ᶠ y in 𝓝 p, y ∈ S ↔ F y ∈ Q) :
    ∃ V : Opens X, p ∈ V ∧ ∃ (r : ℕ) (s : Fin r → A.Ring V),
      ∀ y : V, y.val ∈ S ↔ ∀ i, (s i).val y = 0 := by
  obtain ⟨U,hu,r,s,hs⟩ := (Atlas.analyticIn_univ.mpr h) (F p) trivial
  have ht : Tendsto F (𝓝 p) (𝓝 (F p)) := hf.1
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp
    (he.and (hf.eventually.and (ht.eventually (U.isOpen.eventually_mem hu))))
  let W : Opens X := ⟨V,ho⟩
  let t (i : Fin r) := A.ofGood W (Atlas.extend (s i) ∘ F)
    (fun _ hy => (Atlas.extend_good (s i) (hV hy).2.2).comp (hV hy).2.1)
  refine ⟨W,hp,r,t,?_⟩
  intro y
  let z : U := ⟨F y.val,(hV y.property).2.2⟩
  refine ((hV y.property).1.trans (hs z)).trans (forall_congr' fun i => ?_)
  exact iff_of_eq (congrArg (· = 0) (Atlas.extend_eq (s i) z).symm)

/-- On a single chart one divides the threshold by 2π, because
currentNumber is normalized by (173), whereas number uses log ‖·‖². -/
theorem chart_analytic (b : A.Pure n) (hn : 0 < n) (P : Data A) (p : X)
    (hc : 0 < c) :
    ∃ V : Opens X, p ∈ V ∧ ∃ (r : ℕ) (s : Fin r → A.Ring V),
      ∀ y : V, y.val ∈ level P.toGlobal c ↔ ∀ i, (s i).val y = 0 := by
  let e := A.chart p
  let : NeZero e.dim := ⟨fun he => hn.ne' ((b p).symm.trans he)⟩
  let D := region e (P.domain p)
  let f := P.function p ∘ e.e.symm
  have hp : e.e p ∈ D := mem_coords (A.mem p) (P.center p)
  have hh : PotentialCurrent.Potential D f := (P.valid p).local (A.admits_chart p)
  have hπ : 0 < 2 * Real.pi := by positivity
  have h := euclidean hh.psh (fun _ hy => hh.valid hy) (div_pos hc hπ)
  let F : X → D := fun y => if h : e.e y ∈ D then ⟨e.e y,h⟩ else ⟨e.e p,hp⟩
  have he : ∀ᶠ y in 𝓝 p, (F y).val = e.e y := by
    filter_upwards [(e.e.continuousAt (A.mem p)).eventually (D.isOpen.eventually_mem hp)]
      with y hy
    dsimp only [F]
    rw [dite_eq_left (show e.e y ∈ D from hy)]
  have hf : A.RegularAt (Atlas.domain D) F p :=
    domain_target_iff.mpr ((good_chart (A.admits_chart p) (A.mem p)).congr (he.mono fun _ hy => hy.symm))
  apply local_equations h hf
  filter_upwards [he,e.e.open_source.eventually_mem (A.mem p),
    (P.domain p).isOpen.eventually_mem (P.center p)] with y hy hy' hD
  change c ≤ currentNumber P.toGlobal y ↔ c / (2 * Real.pi) ≤ number f (F y).val
  rw [hy,P.lelong_eq p hD,lelong_chart (A.admits_chart p) hy',div_le_iff₀' hπ]

theorem atlas_analytic (b : A.Pure n) (hn : 0 < n) (T : Global A) (hc : 0 < c) :
    A.AnalyticSubset (level T c) := by
  obtain ⟨P,rfl⟩ : ∃ P : Data A, P.toGlobal = T := Quotient.exists_rep T
  exact fun p => chart_analytic b hn P p hc

end ANNS.ChapterIII.SiuLevels


