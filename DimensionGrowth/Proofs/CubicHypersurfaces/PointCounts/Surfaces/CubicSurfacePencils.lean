/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfaceTestLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Two planes whose sections contain no rational surface line can be
chosen from a fixed finite family. A bad member of a pencil contains a
line through one of at most three nonvertex points on its axis. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- Twenty distinct members of the pencil on a fixed rational axis. -/
theorem twentyPlanes_through_line (L : Submodule k (Vec k 4)) (rank : finrank k L = 2) :
    ∃ H : Fin 20 → Submodule k (Vec k 4), (∀ i, finrank k (H i) = 3) ∧
      (∀ i, L ≤ H i) ∧ ∀ i j, i ≠ j → H i ⊓ H j = L := by
  have two := L.finrank_quotient_add_finrank
  rw [rank,finrank_fin_fun] at two
  let b := finBasisOfFinrankEq k (Vec k 4 ⧸ L) (show finrank k (Vec k 4 ⧸ L) = 2 by omega)
  let q := b.equivFun.toLinearMap.comp L.mkQ
  have sur : Function.Surjective q := b.equivFun.surjective.comp (LinearMap.range_eq_top.mp L.range_mkQ)
  have ker (x) : q x = 0 ↔ x ∈ L := by
    change b.equivFun (L.mkQ x) = 0 ↔ _
    rw [b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero L
  let f (i : Fin 20) : Vec k 4 →ₗ[k] k :=
    ((LinearMap.proj 0).comp q) - (i.val : k) • ((LinearMap.proj 1).comp q)
  have val (i : Fin 20) (x) : f i x = q x 0 - (i.val:k)*q x 1 := rfl
  obtain ⟨x, hx⟩ := sur ![1,0]
  have nonzero (i) : f i ≠ 0 := by
    intro zero
    have h : f i x = 0 := zero ▸ rfl
    simp [val,hx] at h
  have below (i) : L ≤ LinearMap.ker (f i) := fun y hy ↦ by
    change f i y = 0
    simp [val,(ker y).mpr hy]
  refine ⟨fun i ↦ LinearMap.ker (f i),fun i ↦ ?_,below,?_⟩
  · have h := Module.Dual.finrank_ker_add_one_of_ne_zero (nonzero i)
    rw [finrank_fin_fun] at h
    change finrank k (LinearMap.ker (f i)) = 3
    omega
  · intro i j ne
    refine le_antisymm (fun y hy ↦ (ker y).mp ?_) (le_inf (below _) (below _))
    have h₁ := sub_eq_zero.mp ((val i y).symm.trans (LinearMap.mem_ker.mp hy.1))
    have h₂ := sub_eq_zero.mp ((val j y).symm.trans (LinearMap.mem_ker.mp hy.2))
    have nij : (i.val:k) ≠ (j.val:k) := fun h ↦ ne (Fin.ext (Nat.cast_injective h))
    have zero : q y 1 = 0 := (mul_eq_zero.mp (show ((i.val:k)-j.val)*q y 1 = 0 by
      rw [sub_mul,← h₁,← h₂,sub_self])).resolve_left (sub_ne_zero.mpr nij)
    ext t
    fin_cases t
    · simpa [zero] using h₁
    · exact zero

theorem surfaceLines_through_point {F : Poly k 4} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (p : Point k 4) (nv : p.rep ∉ cubicVertexSpace F) :
    CardBound {U ∈ surfaceLines F | p ∈ linearPoints U} 6 := by
  obtain ⟨fin, count⟩ := cubicLinearSpaces_through_nonvertex (d := 1) hom irr p.rep nv
  have sub : {U ∈ surfaceLines F | p ∈ linearPoints U} ⊆
      {U : Submodule k (Vec k 4) | finrank k U = 2 ∧ p.rep ∈ U ∧ ∀ x ∈ U, eval x F = 0} :=
    fun U h ↦ ⟨h.1.1,h.2,h.1.2⟩
  exact ⟨fin.subset sub, by exact_mod_cast (Set.ncard_le_ncard sub fin).trans count⟩

theorem cubicSurface_lines_meeting_axis {F : Poly k 4} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (L : Submodule k (Vec k 4)) (rank : finrank k L = 2) (proper : L ∉ surfaceLines F)
    (avoid : Disjoint L (cubicVertexSpace F)) :
    CardBound {U ∈ surfaceLines F | ∃ p ∈ linearPoints L, p ∈ linearPoints U} 18 := by
  let X := hypersurface F ∩ linearPoints L
  have pts := cubicSurface_smallSpan_proper F hom L rank.le proper
  have bound := cardBound_of_set_cover pts
    {U ∈ surfaceLines F | ∃ p ∈ linearPoints L, p ∈ linearPoints U}
    (fun p : X ↦ {U ∈ surfaceLines F | p.val ∈ linearPoints U}) (by
      rintro U ⟨line,p,hl,hu⟩
      exact ⟨⟨p,line.2 _ hu,hl⟩,line,hu⟩) (by norm_num : (0:ℝ) ≤ 6)
    (fun p ↦ surfaceLines_through_point hom irr p.val (fun h ↦
      p.val.rep_ne_zero (Submodule.disjoint_def.mp avoid _ p.property.2 h)))
  exact bound.weaken (by norm_num)

omit [CharZero k] in
/-- Two rank-two subspaces of one vector plane of rank three share a
rational projective point. -/
theorem lines_in_plane_meet (L U H : Submodule k (Vec k 4)) (lr : finrank k L = 2)
    (ur : finrank k U = 2) (hr : finrank k H = 3) (lh : L ≤ H) (uh : U ≤ H) :
    ∃ p ∈ linearPoints L, p ∈ linearPoints U := by
  have dim := Submodule.finrank_sup_add_finrank_inf_eq L U
  have le := Submodule.finrank_mono (sup_le lh uh)
  have nz : L ⊓ U ≠ ⊥ := by
    intro eq
    rw [eq,finrank_bot,lr,ur] at dim
    omega
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨a,eq⟩ := Projectivization.exists_smul_eq_mk_rep k x nx
  refine ⟨Projectivization.mk k x nx,?_,?_⟩
  · change (Projectivization.mk k x nx).rep ∈ L
    rw [← eq]; exact L.smul_mem a hx.1
  · change (Projectivization.mk k x nx).rep ∈ U
    rw [← eq]; exact U.smul_mem a hx.2

/-- At most eighteen parameters in any family of distinct planes through
the same proper, vertex-free axis can contain a surface line. The
parameter set itself may be infinite. -/
theorem cubicPencil_lineParameters {ι : Type} {F : Poly k 4} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (L : Submodule k (Vec k 4)) (lr : finrank k L = 2) (proper : L ∉ surfaceLines F)
    (avoid : Disjoint L (cubicVertexSpace F)) (H : ι → Submodule k (Vec k 4))
    (hr : ∀ i, finrank k (H i) = 3) (lh : ∀ i, L ≤ H i)
    (inter : ∀ i j, i ≠ j → H i ⊓ H j = L) :
    CardBound {i | ∃ U ∈ surfaceLines F, U ≤ H i} 18 := by
  classical
  let bad := {i | ∃ U ∈ surfaceLines F, U ≤ H i}
  let S := {U ∈ surfaceLines F | ∃ p ∈ linearPoints L, p ∈ linearPoints U}
  have bound := cubicSurface_lines_meeting_axis hom irr L lr proper avoid
  choose U line below using fun i : bad ↦ i.property
  let witness (i : bad) : S := ⟨U i,line i,lines_in_plane_meet L (U i) _ lr (line i).1 (hr _) (lh _) (below i)⟩
  have inj : Function.Injective witness := by
    intro i j eq
    by_contra ne
    have ij : i.val ≠ j.val := fun h ↦ ne (Subtype.ext h)
    have same : U i = U j := congrArg Subtype.val eq
    have sub : U i ≤ L := (le_inf (below i) (same ▸ below j)).trans_eq (inter _ _ ij)
    have iden := Submodule.eq_of_le_of_finrank_le sub (lr.trans (line i).1.symm).le
    exact proper (iden ▸ line i)
  let _ : Finite S := bound.1.to_subtype
  let _ : Finite bad := Finite.of_injective witness inj
  have count := Nat.card_le_card_of_injective witness inj
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at count
  exact ⟨Set.toFinite bad,(Nat.cast_le.mpr count).trans bound.2⟩

/-- Two line-free members can be selected from twenty planes. -/
theorem cubicPencil_two_good {F : Poly k 4} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (L : Submodule k (Vec k 4)) (lr : finrank k L = 2) (proper : L ∉ surfaceLines F)
    (avoid : Disjoint L (cubicVertexSpace F)) (H : Fin 20 → Submodule k (Vec k 4))
    (hr : ∀ i, finrank k (H i) = 3) (lh : ∀ i, L ≤ H i)
    (inter : ∀ i j, i ≠ j → H i ⊓ H j = L) :
    ∃ i j, i ≠ j ∧ (∀ U ∈ surfaceLines F, ¬ U ≤ H i) ∧ (∀ U ∈ surfaceLines F, ¬ U ≤ H j) := by
  classical
  let bad := Finset.univ.filter fun i ↦ ∃ U ∈ surfaceLines F, U ≤ H i
  have cap := cubicPencil_lineParameters hom irr L lr proper avoid H hr lh inter
  have eq : (bad : Set (Fin 20)) = {i | ∃ U ∈ surfaceLines F, U ≤ H i} := by ext; simp [bad]
  rw [← eq,CardBound,Set.ncard_coe_finset] at cap
  have count : bad.card ≤ 18 := by exact_mod_cast cap.2
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp (show 1 < badᶜ.card by
    rw [Finset.card_compl,Fintype.card_fin]; omega)
  have good (t) (ht : t ∈ badᶜ) (W) (hw : W ∈ surfaceLines F) (le : W ≤ H t) : False :=
    (Finset.mem_compl.mp ht) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,W,hw,le⟩)
  exact ⟨i,j,ij,good _ hi,good _ hj⟩

/-- Finite tests chosen before the cubic. The two successful planes
meet on an axis disjoint from the vertex. -/
theorem cubicSurface_testPlanes (k : Type) [Field k] [CharZero k] :
    ∃ planes : Finset (Submodule k (Vec k 4)), (∀ P ∈ planes, finrank k P = 3) ∧
      ∀ F : Poly k 4, F.IsHomogeneous 3 → Irreducible F → ∃ A ∈ planes, ∃ B ∈ planes,
        (∀ U ∈ surfaceLines F, ¬ U ≤ A) ∧ (∀ U ∈ surfaceLines F, ¬ U ≤ B) ∧
        finrank k (A ⊓ B : Submodule k (Vec k 4)) = 2 ∧ Disjoint (A ⊓ B) (cubicVertexSpace F) := by
  classical
  obtain ⟨axes,rank,select⟩ := cubicSurface_testAxes k
  choose H hr lh inter using fun L : axes ↦ twentyPlanes_through_line L.val (rank L.val L.property)
  let planes := Finset.univ.image (fun p : axes × Fin 20 ↦ H p.1 p.2)
  have member (L : axes) (i) : H L i ∈ planes := Finset.mem_image_of_mem _ (Finset.mem_univ (L,i))
  refine ⟨planes,?_,?_⟩
  · rintro P hP
    obtain ⟨⟨L,i⟩,_,rfl⟩ := Finset.mem_image.mp hP
    exact hr L i
  · intro F hom irr
    obtain ⟨L,mem,proper,avoid⟩ := select F hom irr
    let t : axes := ⟨L,mem⟩
    obtain ⟨i,j,ne,gi,gj⟩ := cubicPencil_two_good hom irr L (rank L mem) proper avoid
      (H t) (hr t) (lh t) (inter t)
    exact ⟨_,member t i,_,member t j,gi,gj,inter t i j ne ▸ rank L mem,inter t i j ne ▸ avoid⟩

end DimensionGrowth
