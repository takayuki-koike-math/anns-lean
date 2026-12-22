module

public import ANNSUedaBridge.GlobalJetStable
public import ANNS.ChapterII.TowerDifference

/-! # ANNS IV.2.28. Mittag-Leffler for global jets and the difference equation of II.3.119. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false


open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open scoped ContDiff Manifold
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterII.OrderedCech.Comparison
open Line.GlobalJet
open scoped Line.GlobalJet
namespace JetSystem
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X}

def sections (C : Set X) : ℕᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj i := AddCommGrpCat.of (Space C i.unop)
  map {i j} f := AddCommGrpCat.ofHom (down C (leOfHom f.unop)).toAddMonoidHom
  map_id i := by
    ext s : 2
    apply Line.GlobalJet.ext
    intro p
    change ev p _ (down C (le_refl i.unop) s) = ev p i.unop s
    rw [ev_down]
    obtain ⟨_,he⟩ := Ideal.Quotient.mk_surjective (ev p i.unop s)
    rw [← he]
    rfl
  map_comp f g := by
    ext s : 2
    exact (down_comp (leOfHom g.unop) (leOfHom f.unop) s).symm

theorem mittag (h : ∀ n,FiniteDimensional ℂ (Space C n)) : Towers.ML (sections C) := by
  rintro ⟨m⟩
  obtain ⟨k,hk⟩ := IsArtinian.monotone_stabilizes (images C m)
  refine ⟨op (m+k),(homOfLE (Nat.le_add_right m k)).op,?_⟩
  rintro ⟨n⟩ g x ⟨y,rfl⟩
  have hm : m ≤ n := leOfHom g.unop
  have e : LinearMap.range (down C (Nat.le_add_right m k)) =
      LinearMap.range (down C (Nat.le_add_right m (k+n))) :=
    congrArg OrderDual.ofDual (hk _ (Nat.le_add_right k n))
  have h' : down C (Nat.le_add_right m k) y ∈
      LinearMap.range (down C (Nat.le_add_right m (k+n))) := by
    rw [← e]
    exact LinearMap.mem_range_self _ _
  obtain ⟨z,hz⟩ := h'
  have hn : n ≤ m + (k+n) := by omega
  exact ⟨down C hn z,(down_comp hm hn z).trans hz⟩

/-- Use the difference equation of II.3.119 on global finite jets. -/
theorem difference (h : ∀ n,FiniteDimensional ℂ (Space C n)) (b : ∀ n,Space C n) :
    ∃ a : ∀ n,Space C n,∀ n,a n - down C (Nat.le_succ n) (a (n+1)) = b n := by
  obtain ⟨a,ha⟩ := Towers.delta_surjective (sections C) (mittag h) b
  exact ⟨a,fun n => congrFun ha n⟩

end JetSystem
end
end ANNS.ChapterIV.JetTopology
