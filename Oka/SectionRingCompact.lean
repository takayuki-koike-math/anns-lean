module

public import Oka.SectionRingFaithful
public import Oka.ConvexInterpolation

/-! Boundedness for all holomorphic functions characterizes relative compactness in a Stein space. Surjectivity of pullback forces properness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

theorem eval_continuous (s : Obj X) : Continuous (fun x : X => eval x s) := by
  simp only [eval_eq]
  exact X.A.continuous _

theorem compact_iff (H : IsStein X.A) {K : Set X} (h : IsClosed K) :
    IsCompact K ↔ ∀ s : Obj X, ∃ r : ℝ, ∀ x ∈ K, ‖eval x s‖ ≤ r := by
  constructor
  · intro k s
    exact k.exists_bound_of_continuousOn (eval_continuous s).continuousOn
  intro e
  by_contra t
  obtain ⟨D,i,d,l,g,b⟩ := Convexity.unbounded_on h t
  obtain ⟨s,hs⟩ := (Convexity.interpolation_iff X.atlas).mp H D d l g
  obtain ⟨u,rfl⟩ := X.T.map_surjective H X.coherent s
  obtain ⟨r,hr⟩ := e u
  obtain ⟨x,hx⟩ := b r
  rw [← hs,← eval_eq] at hx
  exact hx.not_ge (hr _ (i x.property))

theorem relatively_compact_iff (H : IsStein X.A) (K : Set X) :
    IsCompact (closure K) ↔ ∀ s : Obj X, ∃ r : ℝ, ∀ x ∈ K, ‖eval x s‖ ≤ r := by
  rw [compact_iff H isClosed_closure]
  refine ⟨fun h s => ?_,fun h s => ?_⟩
  · obtain ⟨r,k⟩ := h s
    exact ⟨r,fun x j => k x (subset_closure j)⟩
  · obtain ⟨r,k⟩ := h s
    exact ⟨r,fun _ e => closure_minimal (show K ⊆ {x | ‖eval x s‖ ≤ r} from fun _ t => k _ t)
      (isClosed_le (eval_continuous s).norm continuous_const) e⟩

theorem proper_of_surjective (H : IsStein X.A) (f : X ⟶ Y)
    (h : Function.Surjective (map f)) : IsProperMap f.base := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨f.base.hom.continuous,fun K k => ?_⟩
  apply (compact_iff H (k.isClosed.preimage f.base.hom.continuous)).mpr
  intro s
  obtain ⟨u,rfl⟩ := h s
  obtain ⟨r,l⟩ := k.exists_bound_of_continuousOn (eval_continuous u).continuousOn
  refine ⟨r,fun x e => ?_⟩
  rw [eval_map]
  exact l (f.base x) e
end Oka.Grauert.AnalyticSpace.SectionRing
