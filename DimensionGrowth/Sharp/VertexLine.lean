/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DerivativeRows
public import DimensionGrowth.Sharp.Vertex
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima
import Mathlib.Tactic

/-! Select only one short integral vector. No assumption on the rank of the
entire vertex or the size of its other successive minima is needed. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem firstVector (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ A > (0:ℝ), ∀ U : Submodule K (Vec K n), U ≠ ⊥ →
      ∃ v ∈ U, v ≠ 0 ∧ v ∈ integralBox K n (A*planeHeight U) := by
  obtain ⟨a,ha,mins⟩ := latticeMinima K n
  refine ⟨a+1,by linarith,?_⟩
  intro U nz
  have rank := Submodule.one_le_finrank_iff.mpr nz
  let i : Fin (finrank K U) := ⟨0,rank⟩
  let f (j : Fin (finrank K U)) := relMinimum U (j.val+1)
  have units (j) : 1 ≤ f j := relMinimum_one_le U (by omega) j.isLt
  have other : 1 ≤ ∏ j ∈ Finset.univ.erase i, f j := Finset.one_le_prod₀ fun j _ ↦ units j
  have small : relMinimum U 1 ≤ a*planeHeight U := calc
    _ ≤ (∏ j ∈ Finset.univ.erase i, f j)* f i :=
      le_mul_of_one_le_left (zero_le_one.trans (units i)) other
    _ = ∏ j, f j := Finset.prod_erase_mul _ _ (Finset.mem_univ _)
    _ ≤ _ := (mins U).2.1
  have pos : 0 < planeHeight U := Height.mulHeight_pos _
  have b := rank_of_relMinimum_lt U rank (show relMinimum U 1 < (a+1)*planeHeight U by linarith)
  by_contra! h
  have bot : integralBoxSpan U ((a+1)*planeHeight U) = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro v ⟨hv,box⟩
    exact (Submodule.mem_bot K).mpr (by by_contra ne; exact h v hv ne box)
  rw [bot,finrank_bot] at b
  omega

theorem vertexLineQuotient {K : Type} [Field K] [NumberField K] {m : ℕ}
    {F : Poly K (1+m)} (U : Submodule K (Vec K (1+m))) (eq : (U : Set _) = vertex F)
    {v : Vec K (1+m)} (hv : v ∈ U) (nz : v ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (inside : v ∈ integralBox K (1+m) T) :
    ∃ (G : Poly K m) (L : Vec K (1+m) →ₗ[K] Vec K m), Function.Surjective L ∧
      (∀ x, eval x F = eval (L x) G) ∧ relMinimum (LinearMap.ker L) 1 ≤ T := by
  let V := K ∙ v
  have sub : V ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have one : finrank K V = 1 := finrank_span_singleton nz
  have dim := V.finrank_quotient_add_finrank
  rw [one,finrank_fin_fun] at dim
  let e := (finBasisOfFinrankEq K (Vec K (1+m) ⧸ V) (Nat.add_right_cancel (dim.trans (Nat.add_comm 1 m)))).equivFun
  let L := e.toLinearMap.comp V.mkQ
  have onto : Function.Surjective L := e.surjective.comp V.mkQ_surjective
  have ker : LinearMap.ker L = V := by
    ext x
    change e (V.mkQ x) = 0 ↔ x ∈ V
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero V
  obtain ⟨J,sec⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  refine ⟨linearPullback J F,L,onto,?_,?_⟩
  · intro x
    let w := x - J (L x)
    have hw : w ∈ LinearMap.ker L := LinearMap.mem_ker.mpr (by
      dsimp only [w]
      rw [map_sub,show L (J (L x)) = L x from DFunLike.congr_fun sec _,sub_self])
    have vertexW : w ∈ vertex F := by rw [←eq]; exact sub (ker ▸ hw)
    have shift := eval_add_vertex F vertexW (J (L x)) 1
    rw [one_smul, show J (L x)+w = x by dsimp only [w]; abel] at shift
    rwa [eval_linearPullback]
  · have mem : v ∈ integralBoxSpan V T :=
      Submodule.subset_span ⟨Submodule.mem_span_singleton_self v,inside⟩
    rw [ker]
    exact relMinimum_le_of_rank V hT (Submodule.one_le_finrank_iff.mpr
      (fun h ↦ nz ((Submodule.mem_bot K).mp (h ▸ mem))))

theorem smallVertexCount (K : Type) [Field K] [NumberField K] (m δ : ℕ)
    (hm : 3 ≤ m) (hd : 3 ≤ δ) (base : 4 ≤ m → sharpHypersurfaceAt K (m-2) δ) :
    ∃ C > (0:ℝ), ∀ F : Poly K (1+m), geoForm δ F →
      (∃ v ∈ vertex F, v ≠ 0) → ∀ B : ℝ, 2 ≤ B → (coeffHeight F)^(1+m) ≤ B →
      CardBound (atHeight (hypersurface F) B) (C*B^(1+m-2)) := by
  obtain ⟨a,ha,vertexBound⟩ := vertexHeightByDegree K (1+m) δ (by omega)
  obtain ⟨D,hD,first⟩ := firstVector K (1+m)
  have ap := zero_lt_one.trans_le ha
  obtain ⟨C,hC,count⟩ := Result.sharpVertex K 1 m δ hm hd base (D*a) (by positivity)
  refine ⟨C,hC,?_⟩
  rintro F geo ⟨v,hv,nz⟩ B hb low
  obtain ⟨U,eq,cap⟩ := vertexBound F geo.1
  have nonzero : U ≠ ⊥ := by
    rw [←eq] at hv
    exact fun h ↦ nz ((Submodule.mem_bot K).mp (h ▸ hv))
  obtain ⟨w,hw,wn,bw⟩ := first U nonzero
  have jp : 0 < planeHeight U := Height.mulHeight_pos _
  obtain ⟨G,L,onto,values,short⟩ := vertexLineQuotient U eq hw wn (by positivity) bw
  exact count F G L geo onto values B hb (short.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cap.trans (mul_le_mul_of_nonneg_left low ap.le)) hD.le))

end DimensionGrowth
