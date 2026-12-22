module

public import ANNS.ChapterIII.LeviLeaves
public import ANNS.ChapterIII.LeafAtlas
public import ANNS.ChapterIII.ManifoldIdentity

/-! # ANNS III.2.189. The maximum modulus principle on immersed dense Levi leaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.LeviLeaf

open ComplexTangent Hypersurface Defining Set Filter
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {M : Set X}

open Function Cartan.Boundary.Concavity

variable {A : Atlas X} {f : X → ℂ}

/-- The leaf carries its own topology. Only density of the image is tested in X. -/
def DenseLeaf (A : Atlas X) (M : Set X) (x : X) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (_ : PreconnectedSpace L)
    (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E L) (n : ℕ) (ι : L → X) (p : L),
    Integral E A M ι (n+1) ∧ ι p = x ∧ M ⊆ closure (range ι)

theorem along_integral {L E : Type} [TopologicalSpace L] [PreconnectedSpace L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E L]
    {n : ℕ} {ι : L → X} (h : Integral E A M ι (n+1))
    (a : ∀ z, A.Good f z) (p : L) (m : IsMaxOn (norm ∘ f) M (ι p)) :
    ∀ q, f (ι q) = f (ι p) := by
  have b (q : L) : h.complexAtlas.Good (f ∘ ι) q := (a _).comp (h.regular q)
  have j : IsLocalMax (norm ∘ (f ∘ ι)) p :=
    Filter.Eventually.of_forall fun q => m (h.into q)
  exact fun q => peak (W:=⊤) (fun z _ => b z) isPreconnected_univ
    (x:=p) trivial j (show q ∈ (⊤ : Opens L) from trivial)

theorem DenseLeaf.constant {x : X} (d : DenseLeaf A M x)
    (a : ∀ z, A.Good f z) (m : IsMaxOn (norm ∘ f) M x) : ∀ z ∈ M, f z = f x := by
  obtain ⟨L,t,k,E,w,h,l,c,n,ι,p,g,rfl,u⟩ := d
  have v : range ι ⊆ {y | f y = f (ι p)} := by
    rintro _ ⟨q,rfl⟩
    exact along_integral g a p m q
  exact fun _ hz => closure_minimal v (isClosed_eq
    (continuous_iff_continuousAt.mpr fun y => (a y).continuousAt) continuous_const) (u hz)

theorem on_compact (k : IsCompact M) (s : M.Nonempty) (d : ∀ x ∈ M, DenseLeaf A M x)
    (a : ∀ z, A.Good f z) : ∃ c : ℂ, ∀ z ∈ M, f z = c := by
  have b : Continuous f := continuous_iff_continuousAt.mpr fun y => (a y).continuousAt
  obtain ⟨x,hx,m⟩ := k.exists_isMaxOn s b.norm.continuousOn
  exact ⟨f x,(d x hx).constant a m⟩

end ANNS.ChapterIII.ComplexGeometry.LeviLeaf
