import ANNS.ChapterIII.KodairaExactConverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6100
set_option maxHeartbeats 1900000

section

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry
open HolBundle.Presentation ProjectiveMetric
open Bidegree Bidegree.WithFrame.Connection ComplexTangent

noncomputable section

open HolBundle ProjectiveAtlas KodairaEmbedding KodairaEmbedding.RootForms

variable {n m : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) (h g : L.data.Metric) (k : (Line.power L m).data.Metric)
    {F : X → Space n} (hi : A.Immersion (standard n) F)
    {σ : H (n+1) →ₗ[ℂ] Global (Line.power L m)}

example (a : L.data.Display) (x : X) (hx : x ∈ a.base) :
    realAt (h.chernReal ⊤) a x = (2 * Real.pi)⁻¹ • h.iCurvature a x :=
  chern_at L h a hx

example (a : L.data.Display) (b : K.data.Display) (x : X) (ha : x ∈ a.base)
    (hb : x ∈ b.base) (v : K.data.RealForms ⊤ 2) :
    realAt (reframe K L v) a x = realAt v (aligned a b) x :=
  reframe_at v a b ha hb

example : reframe K L (fs K hi) = fs L hi := reframe_fs K L hi

example : L.data.realD ⊤ 2 (fs L hi) = 0 := fs_closed L hi

example (hs : BySections σ F) :
    ∃ h : (Line.power L m).data.Metric, h.IsPositive ∧ h.chernReal ⊤ = fs (Line.power L m) hi :=
  system (Line.power L m) hi hs

example (f : L.data.Metric) (he : ∀ y, h.ψ g y = h.ψ f y) : g = f :=
  same_ratio L h g f he

variable [T2Space X] [ParacompactSpace X]

example (y : X) :
    (powerMetric L h m).ψ (powerMetric L g m) y = (m:ℝ) * h.ψ g y :=
  ratio_power L h g m y

example (hm : 0 < m) : powerMetric L (rootMetric L h k) m = k :=
  power_root L h k hm

example (hm : 0 < m) : rootMetric L h (powerMetric L g m) = g :=
  root_power L h g hm

example (hm : 0 < m) : rootMetric L h k = rootMetric L g k :=
  root_independent L h g k hm

example (hm : 0 < m) : (equivalence L h hm).symm k = rootMetric L h k := rfl

example (hm : 0 < m) : (rootMetric L h k).chernReal ⊤ =
    (m:ℝ)⁻¹ • reframe (Line.power L m) L (k.chernReal ⊤) :=
  root_chern L h k hm

example (hm : 0 < m) : reframe (Line.power L m) L ((powerMetric L h m).chernReal ⊤) =
    (m:ℝ) • h.chernReal ⊤ :=
  power_chern L h hm

example (hm : 0 < m) (hs : BySections σ F) :
    ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ = (m:ℝ)⁻¹ • fs L hi :=
  converse L hi hm hs

example (hm : 0 < m) (hk : k.IsPositive) : ∃! h : L.data.Metric,
    powerMetric L h m = k ∧ h.IsPositive ∧
    h.chernReal ⊤ = (m:ℝ)⁻¹ • reframe (Line.power L m) L (k.chernReal ⊤) :=
  unique_positive_root L k hm hk

example (hm : 0 < m) (r : Realizes σ F) :
    (rootMetric L h r.systemMetric).IsPositive :=
  (of_realization L h hm r).1

example (hm : 0 < m) (r : Realizes σ F) :
    ∃! h : L.data.Metric, powerMetric L h m = r.systemMetric ∧ h.IsPositive ∧
      h.chernReal ⊤ = (m:ℝ)⁻¹ • fs L r.immersion :=
  exact_converse L hm r

omit [ParacompactSpace X] in
example [CompactSpace X] (hp : h.IsPositive) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, VeryAmple (Line.power L m) ∧
      ∀ {k : ℕ} (b : H (k+1) ≃ₗ[ℂ] Global (Line.power L m)),
        ∃ (G : X → Space k) (r : Realizes b.toLinearMap G),
          Chow.AlgebraicEmbedding A G ∧
          (rootMetric L h r.systemMetric).IsPositive ∧
          (rootMetric L h r.systemMetric).chernReal ⊤ = (m:ℝ)⁻¹ • fs L r.immersion ∧
          L.data.realD ⊤ 2 (fs L r.immersion) = 0 :=
  all_powers L h hp

end

#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.reframe
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.aligned
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.aligned_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.reframe_at
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.reframe_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.curvature_matrix
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.pp_smul
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.root_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.chern_at
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.root_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.asMap
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.fs
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.system
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.reframe_fs
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.converse
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.fs_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.of_realization
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.all_powers
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.same_ratio
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.ratio_self
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.ratio_product
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.ratio_power
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.ratio_root
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.power_root
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.root_power
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.root_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.root_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.equivalence
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.power_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.unique_positive_root
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms.exact_converse
