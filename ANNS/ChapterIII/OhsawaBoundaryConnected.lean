module

public import ANNS.ChapterIII.OhsawaUniqueExtension

/-! # ANNS III.2.192. Connectedness of the frontier from extension of exterior germs, without a tubular neighborhood. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter Set Function
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {Ω W U : Opens X}
    {x y : X} {K C S : Set X} {f g : X → ℂ}
variable [T2Space X]

omit [T2Space X] in
theorem collar_cover (v : frontier (Ω : Set X) ⊆ S) :
    closure (Ω : Set X) \ S ⊆ Ω := by
  rw [Ω.isOpen.frontier_eq] at v
  exact fun _ h => Classical.byContradiction fun q => h.2 (v ⟨h.1,q⟩)

theorem AtInfinity.no_separation (h : AtInfinity A Ω) (t : _root_.IsPreconnected (Ω : Set X))
    (l : IsCompact (closure (Ω : Set X))) {P Q : Set X} (p : IsOpen P) (q : IsOpen Q)
    (v : frontier (Ω : Set X) ⊆ P ∪ Q) (d : Disjoint P Q)
    (hx : x ∈ frontier (Ω : Set X)) (xp : x ∈ P)
    (hy : y ∈ frontier (Ω : Set X)) (yq : y ∈ Q) : False := by
  let K := closure (Ω : Set X) \ (P ∪ Q)
  let u (z : X) : ℂ := if z ∈ P then 0 else 1
  have left (z) (hz : z ∈ P) : u =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [p.mem_nhds hz] with _ a using ite_eq_left a
  have right (z) (hz : z ∈ Q) : u =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [q.mem_nhds hz] with _ a using ite_eq_right (fun b => disjoint_left.mp d b a)
  have hu (z) (hz : z ∈ (Ω : Set X) \ K) : A.Good u z := by
    have a : z ∈ P ∪ Q := Classical.byContradiction fun n => hz.2 ⟨subset_closure hz.1,n⟩
    rcases a with a|a
    · exact (show A.Good (fun _ => (0:ℂ)) z from analyticAt_const).congr (left z a).symm
    · exact (show A.Good (fun _ => (1:ℂ)) z from analyticAt_const).congr (right z a).symm
  obtain ⟨g,hg,C,k,i,e⟩ := h K (l.diff (p.union q)) (collar_cover v) u hu
  obtain ⟨a,ha,wa⟩ := outside_point hx k i p xp
  obtain ⟨b,hb,wb⟩ := outside_point hy k i q yq
  have ez : g =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [(Ω.isOpen.sdiff k.isClosed).mem_nhds wa,left a ha] with z hz w
    exact (e hz).symm.trans w
  have vz := Cartan.Boundary.Concavity.identity (g:=fun _ => (0:ℂ)) hg (fun _ _ => analyticAt_const)
    t wa.1 ez wb.1
  exact one_ne_zero (((right b hb).eq_of_nhds.symm.trans (e wb)).trans vz)

theorem AtInfinity.frontier_connected (h : AtInfinity A Ω)
    (t : _root_.IsPreconnected (Ω : Set X)) (l : IsCompact (closure (Ω : Set X)))
    (w : (frontier (Ω : Set X)).Nonempty) : _root_.IsConnected (frontier (Ω : Set X)) := by
  refine ⟨w,(isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).mpr ?_⟩
  intro S T a b c d
  by_contra! bad
  obtain ⟨x,hx,nx⟩ := not_subset.mp bad.2
  obtain ⟨y,hy,ny⟩ := not_subset.mp bad.1
  have k := l.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨P,Q,p,q,i,j,e⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed
    (k.inter_right a) (k.inter_right b) (isClosed_frontier.inter b)
    (d.mono inter_subset_right inter_subset_right)
  apply h.no_separation t l p q _ e hx (i ⟨hx,(c hx).resolve_right nx⟩)
    hy (j ⟨hy,(c hy).resolve_left ny⟩)
  exact fun z hz => (c hz).imp (fun h' => i ⟨hz,h'⟩) (fun h' => j ⟨hz,h'⟩)

end ANNS.ChapterIII.Ohsawa.Hartogs

