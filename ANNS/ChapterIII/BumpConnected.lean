module

public import ANNS.ChapterIII.BumpIntermediate

/-! # ANNS III.2.158. Exclusion of new connected components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1590000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
variable {D₀ : (X → ℝ) → Prop}
variable {a : Coordinate A} {s : Site A} {K : Set X}

/-- No nonempty relatively clopen piece of the enlarged domain can
    avoid the old domain. Otherwise the new defining function would
    attain a negative local minimum inside the ball of modification. -/
theorem meets_old [T2Space X] (b : (V : Set X) ⊆ (U : Set X) ∪ tsupport s.bump)
    (m : s.Describes v V) (d : Smooth A v) (g : ∀ x ∈ s.outer, Regular A v x)
    {L : Set X} (o : IsOpen L) (i : L ⊆ V) (c : closure L ∩ (V : Set X) ⊆ L)
    (n : L.Nonempty) : ((U : Set X) ∩ L).Nonempty := by
  by_contra h
  have u : L ⊆ tsupport s.bump := by
    intro x hx
    exact (b (i hx)).resolve_left fun k => h ⟨x,k,hx⟩
  have r : closure L ⊆ s.dom := (closure_minimal u (isClosed_tsupport _)).trans s.b.support
  have k := s.b.compact.of_isClosed_subset isClosed_closure (r.trans s.b.subset)
  obtain ⟨x,hx,p⟩ := k.exists_isMinOn (n.mono subset_closure)
    (show ContinuousOn v (closure L) from fun _ hy =>
      (d.cont (a := s.b.a) (r hy).1).continuousWithinAt)
  obtain ⟨y,hy⟩ := n
  have j := (m _ (r (subset_closure hy))).mp (i hy)
  have t : v x < 0 := lt_of_le_of_lt (p (subset_closure hy)) j
  have l := c ⟨hx,(m _ (r hx)).mpr t⟩
  exact (g x (s.b.subset (r hx))).not_min (p.isLocalMin
    (mem_of_superset (o.mem_nhds l) subset_closure))

theorem preconnected_step [T2Space X] (l : U ≤ V)
    (b : (V : Set X) ⊆ (U : Set X) ∪ tsupport s.bump)
    (m : s.Describes v V) (d : Smooth A v) (g : ∀ x ∈ s.outer, Regular A v x)
    (h : _root_.IsPreconnected (U : Set X)) : _root_.IsPreconnected (V : Set X) := by
  intro D E o w i u t
  by_contra y
  have r : ∀ (G H : Set X), IsOpen G → IsOpen H → (V : Set X) ⊆ G ∪ H →
      ¬ ((V : Set X) ∩ (G ∩ H)).Nonempty → ((V : Set X) ∩ G).Nonempty →
      ((U : Set X) ∩ G).Nonempty := by
    intro G H og oh a j n
    have c : closure ((V : Set X) ∩ G) ∩ (V : Set X) ⊆ (V : Set X) ∩ G := by
      rintro x ⟨z,vx⟩
      refine ⟨vx,(a vx).resolve_right ?_⟩
      intro q
      obtain ⟨p,q₁,pv,pg⟩ := mem_closure_iff_nhds.mp z _ (oh.mem_nhds q)
      exact j ⟨p,pv,pg,q₁⟩
    obtain ⟨p,q,_,pg⟩ := meets_old b m d g (V.isOpen.inter og) inter_subset_left c n
    exact ⟨p,q,pg⟩
  obtain ⟨x,hx,a⟩ := h D E o w (fun _ z => i (l z)) (r D E o w i y u)
    (r E D w o (by rwa [union_comm]) (by rwa [inter_comm E]) t)
  exact y ⟨x,l hx,a⟩

theorem ChainOf.preconnected [T2Space X] (h : ChainOf P (StrictControl P) U v V)
    (c : _root_.IsPreconnected (U : Set X)) : _root_.IsPreconnected (V : Set X) := by
  induction h with
  | start => exact c
  | @step w Q u j t ht g e ih =>
    exact preconnected_step (s := P j) le_sup_left
      (u.valid.difference _ (g j)) ((u.valid.enlarge j ht.le g).desc j) e.1 (e.2 j) ih

theorem ChainOf.connected [T2Space X] (h : ChainOf P (StrictControl P) U v V)
    (c : _root_.IsConnected (U : Set X)) : _root_.IsConnected (V : Set X) :=
  ⟨c.1.mono h.bumped.le,h.preconnected c.2⟩

end ANNS.ChapterIII.Bumping.Support
