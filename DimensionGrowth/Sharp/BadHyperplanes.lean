/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PencilTest
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Tactic

/-! Bad hyperplanes over a fixed number field. A bounded ternary frame
gives three small integral labels. Each label has uniformly bounded fibres. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
open SharpPencil

def Claim.sharpBadHyperplanes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m δ : ℕ), 2 ≤ m → 2 ≤ δ →
    ∃ C > (0:ℝ), ∀ F : Poly K (m+1), geoForm δ F → ∀ R ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K (m+1)) |
        finrank K U = m ∧ planeHeight U ≤ R ∧ bad F δ U} (C * R^3)

theorem Result.sharpBadHyperplanes : Claim.sharpBadHyperplanes := by
  classical
  intro K _ _ m δ hm hd
  let D := ((δ+1)*δ+1)*δ
  let ι := algebraMap K (Alg K)
  let k := finrank ℚ K
  obtain ⟨c,hc,balance⟩ := balancedIntegralTuple K
  let A := ((m+1:ℕ):ℝ)^k*c*((D+1:ℕ):ℝ)^k
  have one : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_cast; omega)) hc)
    (one_le_pow₀ (by norm_cast; omega))
  have ap := zero_lt_one.trans_le one
  refine ⟨(3^k*A)^3*((D+1:ℕ):ℝ)^(m+1),by positivity,?_⟩
  intro F geo R hr
  let e : Fin 3 ⊕ Fin (m-2) ≃ Fin (m+1) := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨P,np,dP,test⟩ := SharpFrame.frameCertificate e (geometric F) (geo.1.map ι) geo.2 hd
  obtain ⟨z,nz⟩ := boundedPolynomialValue (d:=D) P np dP
  let Y (i : Fin 3) (j : Fin (m+1)) := ((z (finProdFinEquiv (i,j))).val : K)
  have origin : eval (ternaryFrameEntries (fun i ↦ ι ∘ Y i)) P ≠ 0 := by
    have eq : ternaryFrameEntries (fun i ↦ ι ∘ Y i) = fun j ↦ ((z j).val:Alg K) := by
      funext j
      change ι ((z (finProdFinEquiv (finProdFinEquiv.symm j))).val:K) = _
      rw [Equiv.apply_symm_apply,map_natCast]
    rwa [eq]
  have small (i) : Y i ∈ integralBox K (m+1) (((D+1:ℕ):ℝ)^k) := by
    refine ⟨fun _ ↦ isIntegral_natCast _,fun j v ↦ ?_⟩
    dsimp [Y]
    rw [v.map_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (z _).isLt.le) _
  let S := {U : Submodule K (Vec K (m+1)) | finrank K U = m ∧ planeHeight U ≤ R ∧ bad F δ U}
  have normal (U : S) : ∃ a : Vec K (m+1), LinearMap.ker (dotProductEquiv K _ a) = U.val ∧
      a ∈ integralBox K (m+1) (c*R) := by
    obtain ⟨b, nb, ker, height⟩ := hyperplane_exists_normal U.val U.property.1
    obtain ⟨s, box⟩ := balance (m+1) b nb
    refine ⟨(s:K) • b, ?_, box.1, fun i v ↦ (box.2 i v).trans ?_⟩
    · rw [←ker]
      ext y
      change ((s:K) • b) ⬝ᵥ y = 0 ↔ b ⬝ᵥ y = 0
      simp only [smul_dotProduct, smul_eq_mul, mul_eq_zero, s.ne_zero, false_or]
    · exact mul_le_mul_of_nonneg_left (height.trans U.property.2.1) (zero_le_one.trans hc)
  choose a ker box using normal
  obtain ⟨finite, width⟩ := integralWidth_card K (A*R) (one_le_mul_of_one_le_of_one_le one hr)
  let W := Fintype.piFinset (fun _ : Fin 3 ↦ finite.toFinset)
  have grid : CardBound (W : Set (Vec K 3)) ((3^k*A*R)^3) := by
    refine ⟨W.finite_toSet,?_⟩
    rw [Set.ncard_coe_finset,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,Nat.cast_pow,← Set.ncard_eq_toFinset_card _ finite,mul_assoc (3^k) A R]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) width _
  let fibre (b : (W : Set (Vec K 3))) := {U | ∃ h : U ∈ S, ∀ i, a ⟨U,h⟩ ⬝ᵥ Y i = b.val i}
  have cover (U) (h : U ∈ S) : ∃ b, U ∈ fibre b := by
    refine ⟨⟨fun i ↦ a ⟨U,h⟩ ⬝ᵥ Y i,Fintype.mem_piFinset.mpr fun i ↦ finite.mem_toFinset.mpr ?_⟩,h,
      fun _ ↦ rfl⟩
    have dot := integralDot_width (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hc hr))
      (by positivity) (box ⟨U,h⟩) (small i)
    rw [show A*R = ((m+1:ℕ):ℝ)^k*(c*R)*((D+1:ℕ):ℝ)^k by dsimp [A]; ring]
    exact dot
  rw [show (3^k*A)^3*((D+1:ℕ):ℝ)^(m+1)*R^3 = (3^k*A*R)^3*((D+1:ℕ):ℝ)^(m+1) by ring]
  refine cardBound_of_set_cover grid S fibre cover (by positivity) ?_
  intro b
  choose V cap hit using choices F geo.1 P Y origin test b.val
  let T := Fintype.piFinset V
  let emb (U : fibre b) : S := ⟨U.val,U.property.choose⟩
  let f (U : fibre b) : T := ⟨ι ∘ a (emb U), Fintype.mem_piFinset.mpr fun j ↦
    hit j _ U.property.choose_spec (by rw [ker]; exact (emb U).property.2.2)⟩
  have inj : Function.Injective f := by
    intro U U' eq
    have same : a (emb U) = a (emb U') :=
      funext fun j ↦ ι.injective (congrFun (congrArg Subtype.val eq) j)
    exact Subtype.ext ((ker (emb U)).symm.trans (by rw [same,ker]))
  have ct : T.card ≤ (D+1)^(m+1) := by
    rw [Fintype.card_piFinset]
    exact (Finset.prod_le_prod (fun j _ ↦ (cap j).trans (Nat.add_le_add dP le_rfl))).trans_eq (by simp [D])
  have cb : (fibre b).ncard ≤ T.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      (show (fibre b).ncard ≤ Nat.card T from Nat.card_le_card_of_injective f inj)
  exact ⟨Finite.of_injective f inj,by exact_mod_cast cb.trans ct⟩

end DimensionGrowth
