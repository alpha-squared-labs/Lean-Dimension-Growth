/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantVertexMinima
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection

/-! Two short directions in a section vertex at the displacement scale
already pay the original cubic count. Singular displacements themselves
are counted by the geometric grid in the original coordinates. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- All integral shifts in one section vertex in a fixed multiple of
the fifth-scale box have size O(L²), or `Claim.twoShortDirections` pays the original count.
Only the original point box must be free of nonzero vertex vectors. -/
theorem rankTwoFlag_boxAlternative (lattice : Claim.latticeMinima) (pair : Claim.twoShortDirections)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A M η : ℝ)
    (ao : 1≤A) (mo : 1≤M) (loss : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ) (H E : Submodule K (Vec K n)),
      geoForm 3 F → ¬singularCodim F 1 → 2≤B → coeffHeight F≤A*B^A →
      invariantSection F H E → shortFree F B → let L := B^(1/5:ℝ)
      CardBound ((E:Set _) ∩ integralBox K n (M*L)) (C*L^2) ∨
        CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  let P := max A ((2*M)^2)
  have po : 1≤P := ao.trans (le_max_left ..)
  obtain ⟨D,dp,direct⟩ := pair K n P η po loss
  obtain ⟨c,co,pack⟩ := shortSubspaceBox_count lattice K n
  let C := max (c*M^2) D
  refine ⟨C,dp.trans_le (le_max_right ..),?_⟩
  intro F B H E geo normal two coeff inv short L
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
  have width_one := one_le_mul_of_one_le_of_one_le mo lo
  let U := integralBoxSpan E (M*L)
  by_cases small : finrank K U ≤ 2
  · left
    apply (pack E _ width_one).weaken
    calc
      _ ≤ c*(M*L)^(finrank K U) := div_le_self (by positivity) (Height.one_le_mulHeight _)
      _ ≤ c*(M*L)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ width_one small) (zero_le_one.trans co)
      _ = (c*M^2)*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  right
  have rank : 3≤finrank K E := (by omega : 3≤finrank K U).trans (Submodule.finrank_mono (integralBoxSpan_le E _))
  obtain ⟨V,leV,dim,_,minV⟩ := firstTwoMinimaPlane E (by omega)
  have qbound := relMinimum_le_of_rank E (zero_le_one.trans width_one) (by change 2≤finrank K U; omega)
  let p := relMinimum V 1
  let q := relMinimum V 2
  have p1 : 1≤p := relMinimum_one_le V le_rfl (by omega)
  have pq : p≤q := relMinimum_mono V (by decide) dim.ge
  have q0 := zero_le_one.trans (p1.trans pq)
  have qle : q≤(2*M)*L := (minV.trans (mul_le_mul_of_nonneg_left qbound (by norm_num))).trans_eq (mul_assoc ..).symm
  have Mp : 1≤2*M := by linarith
  have Mp' : 2*M≤P := (le_self_pow₀ Mp (by decide : (2:ℕ)≠0)).trans (le_max_right ..)
  have sqL : L^2 ≤ Real.sqrt B := by
    dsimp only [L]
    rw [←Real.rpow_mul_natCast bp.le,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
  have sqrtB : Real.sqrt B≤B := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (1/2:ℝ)≤1)
  have both : p*q ≤ P*Real.sqrt B := calc
    _ ≤ ((2*M)*L)*((2*M)*L) := mul_le_mul (pq.trans qle) qle q0 (by positivity)
    _ = (2*M)^2*L^2 := by ring
    _ ≤ _ := mul_le_mul (le_max_right ..) sqL (sq_nonneg _) (zero_le_one.trans po)
  have sp : Real.sqrt p ≤ p := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_le p1 (by norm_num : (1/2:ℝ)≤1)
  have LB : L≤B := by simpa [L] using Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (1/5:ℝ)≤1)
  have wide : coeffHeight F≤P*B^P := coeff.trans (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le bo (le_max_left A _))
    (Real.rpow_nonneg bp.le _) (zero_le_one.trans po))
  have count := direct F H E V B geo normal two wide inv rank short leV dim
    (both.trans (mul_le_mul_of_nonneg_left sqrtB (zero_le_one.trans po)))
    ((mul_le_mul_of_nonneg_right sp q0).trans both) (qle.trans (mul_le_mul Mp' LB (zero_le_one.trans lo) (zero_le_one.trans po)))
  exact count.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))

/-- Singular shifts occupy O(T^(n−5)) points of the actual integral
box when the singular locus has codimension four in the cubic. -/
theorem codimFour_singularBox (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (T : ℝ), F.IsHomogeneous 3 → singularCodim F 4 → 1≤T →
      CardBound {x ∈ integralBox K n T | x∈singularCone F} (C*T^(n-5)) := by
  obtain ⟨c,bound⟩ := boxes.2 (n+max (n+1) 3+1) n
  let A := (3:ℝ)^finrank ℚ K
  have ao : 1≤A := one_le_pow₀ (by norm_num)
  refine ⟨max 1 c*A^(n-5),mul_pos (zero_lt_one.trans_le (le_max_left ..)) (pow_pos (zero_lt_one.trans_le ao) _),?_⟩
  intro F T hom cod width_one
  obtain ⟨e,dim,ambient⟩ := cod
  have ed : e=n-5 := by omega
  let φ := algebraMap K (Alg K)
  let G := geometric F
  have cx : complexity (singularCone G) (n+max (n+1) 3+1) :=
    singularChart_carrier G ▸ Chart.complexity_carrier (singularChart_bounded_general (hom.map φ).totalDegree_le)
  obtain ⟨finite,card⟩ := integralWidth_card K T width_one
  let W := finite.toFinset
  let R := max 1 W.card
  have cards : (R:ℝ)≤A*T := by
    have fit : (W.card:ℝ)≤A*T := by simpa only [W,A,Set.ncard_eq_toFinset_card _ finite] using card
    exact_mod_cast max_le (one_le_mul_of_one_le_of_one_le ao width_one) fit
  have grid := bound (Alg K) (singularCone G) (fun _ ↦ W.image φ) (n-5) R (le_max_left ..) cx
    (Or.inr ⟨e,dim,by exact_mod_cast ed.le⟩) (fun _ ↦ Finset.card_image_le.trans (le_max_right ..))
  have maps : Set.MapsTo (extendVec φ) {x ∈ integralBox K n T | x∈singularCone F}
      (singularCone G ∩ gridSet (fun _ ↦ W.image φ)) := by
    rintro x ⟨hx,sing⟩
    refine ⟨⟨(map_eval φ x F).symm.trans (by rw [sing.1,map_zero]),fun i ↦ ?_⟩,
      fun i ↦ Finset.mem_image_of_mem _ (finite.mem_toFinset.mpr ⟨hx.1 i,hx.2 i⟩)⟩
    change eval (φ ∘ x) (pderiv i (map φ F))=0
    rw [pderiv_map,←map_eval,sing.2 i,map_zero]
  have inj : Function.Injective (extendVec (n:=n) φ) := fun _ _ eq ↦ funext fun i ↦ φ.injective (congrFun eq i)
  refine ⟨Set.Finite.of_injOn maps inj.injOn grid.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn _ maps inj.injOn grid.1)).trans (grid.2.trans ?_)⟩
  calc c*(R:ℝ)^(n-5) ≤ max 1 c*(A*T)^(n-5) := mul_le_mul (le_max_right ..)
         (pow_le_pow_left₀ (Nat.cast_nonneg _) cards _) (by positivity) (zero_le_one.trans (le_max_left ..))
       _ = _ := by rw [mul_pow,mul_assoc]

end DimensionGrowth
