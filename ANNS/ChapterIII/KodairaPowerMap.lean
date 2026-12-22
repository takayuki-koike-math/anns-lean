module

public import ANNS.ChapterIII.KodairaRootPullback

/-! # ANNS v1.2 pp.483–484. The same embedding, algebraic image and the root metric on L -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry HolBundle.Presentation.Hodge

variable {F : X → Space n} {σ : H (n+1) →ₗ[ℂ] Global (Line.power L m)}

theorem fs_closed (hi : A.Immersion (standard n) F) : L.data.realD ⊤ 2 (fs L hi) = 0 := by
  have e := (dualLine n).data.pullReal_d L.data (F:=asMap hi) hi.regular
    ((QuotientLine.metric n).chernReal ⊤)
  have h : (dualLine n).data.realD ⊤ 2 ((QuotientLine.metric n).chernReal ⊤) = 0 :=
    ((QuotientLine.metric n).chernCocycle ⊤).property
  rw [h,map_zero] at e
  exact e.symm

section
variable [T2Space X] [ParacompactSpace X]

/-- This uses the particular metric obtained via the evaluation isomorphism. -/
theorem of_realization (h : L.data.Metric) (hm : 0 < m) (r : Realizes σ F) :
    (rootMetric L h r.systemMetric).IsPositive ∧
    (rootMetric L h r.systemMetric).chernReal ⊤ = (m:ℝ)⁻¹ • fs L r.immersion := by
  refine ⟨root_positive L h _ hm r.system_positive,?_⟩
  rw [root_chern L h _ hm,← r.system_chern]
  exact congrArg ((m:ℝ)⁻¹ • ·) (reframe_fs (Line.power L m) L r.immersion)
end

/-- Choose a single threshold. Every basis of each of these powers
gives the same conclusions for the actual map defined in that basis. -/
theorem all_powers [T2Space X] [CompactSpace X] (h : L.data.Metric) (hp : h.IsPositive) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, VeryAmple (Line.power L m) ∧
      ∀ {k : ℕ} (b : H (k+1) ≃ₗ[ℂ] Global (Line.power L m)),
        ∃ (G : X → Space k) (r : Realizes b.toLinearMap G),
          Chow.AlgebraicEmbedding A G ∧
          (rootMetric L h r.systemMetric).IsPositive ∧
          (rootMetric L h r.systemMetric).chernReal ⊤ = (m:ℝ)⁻¹ • fs L r.immersion ∧
          L.data.realD ⊤ 2 (fs L r.immersion) = 0 := by
  obtain ⟨m₀,he⟩ := algebraic_systems L ⟨h,hp⟩
  refine ⟨m₀+1,Nat.succ_pos _,fun m hm ↦ ?_⟩
  obtain ⟨hv,hb⟩ := he m (Nat.le_of_succ_le hm)
  refine ⟨hv,?_⟩
  intro k b
  obtain ⟨G,r,e⟩ := hb b
  have hh := of_realization L h (lt_of_lt_of_le (Nat.succ_pos _) hm) r
  exact ⟨G,r,e,hh.1,hh.2,fs_closed L r.immersion⟩

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms
