/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.NonsingularOutputSectionVertex
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantVertexMinima
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFivePolarTest
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Counting the single nonsingular binary output on a descended hyperplane.
The output, its kernel and the quadric span are initially given over the
algebraic closure. All heights and counts compare original K-points. -/

public noncomputable section
open Module MvPolynomial

namespace DimensionGrowth

/-- The descended section vertex in the single nonsingular case is small enough
for `Claim.invariantVertexSmallHeight` unless the original cubic has a maximal linear singular component. -/
theorem nonsingularOutput_heightOrLinear (hessianBound : Claim.eightVariableHessian)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n)
    (A₀ : ℝ) (one : 1 ≤ A₀) :
    ∃ D ≥ A₀, ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n))
      (A E S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      geoForm 3 F → effective F = 8 → singularCodim F 3 → 2 ≤ B →
      shortFree F (A₀*B) → coeffHeight F ≤ A₀*B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+3 = n →
      oneBinaryOutput (geometric F) E S (baseSpace H) → (R = 3 ∨ R = 4) →
      ¬polarTest (geometric F) A S (baseSpace H) →
      spanCase F 4 ∨ (6 ≤ finrank K (sectionVertexSpace F H) ∧
        planeHeight (sectionVertexSpace F H) ≤ D*B^((finrank K (sectionVertexSpace F H):ℝ)/3)) := by
  obtain ⟨h,hbound⟩ := hessianBound K n A₀ hn one
  obtain ⟨c,hc,vertexHeight⟩ := nonsingularOutput_originalVertexHeight K n
  let D := max A₀ (c * A₀ * max 1 h)
  have hD : 1 ≤ D := one.trans (le_max_left ..)
  refine ⟨D,le_max_left ..,?_⟩
  intro F B H A E S R cubic eff cod big free low flag dimS output rank failed
  obtain ⟨vertexEq,vertexDim⟩ := oneBinaryOutput_sectionVertex (cubic.1.map _) output
  have active : ∃ d ∈ S, ∃ x ∈ baseSpace H, eval x (polar (geometric F) d) ≠ 0 := by
    by_contra! vanish
    have inclusion : S ≤ sectionVertexSpace (geometric F) (baseSpace H) := fun d hd ↦ ⟨flag.2.1 hd,vanish d hd⟩
    have limit := Submodule.finrank_mono inclusion
    unfold geometric at limit
    rw [vertexEq] at limit
    omega
  rcases hbound F B H A S R eff cubic cod big free low flag dimS active
    (rank.imp_right (fun r ↦ ⟨r,⟨E,output⟩,failed⟩)) with linear | ⟨_,heightH⟩
  · exact Or.inl linear
  right
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have apos := zero_le_one.trans one
  let V := sectionVertexSpace F H
  obtain ⟨_,dimV,heightV⟩ := vertexHeight F H E S cubic.1 output
  change finrank K V+1=finrank (Alg K) S at dimV
  have six : 6 ≤ finrank K V := by omega
  have budget : (19/25:ℝ)+26/25 ≤ (finrank K V:ℝ)/3 := by
    have dim : (6:ℝ) ≤ finrank K V := by exact_mod_cast six
    linarith
  have hV : planeHeight V ≤ D*B^((finrank K V:ℝ)/3) := calc
    _ ≤ c*coeffHeight F*planeHeight H := heightV
    _ ≤ c*(A₀*B^(19/25:ℝ))*(max 1 h*B^(26/25:ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left low hc.le)
        (heightH.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _)))
        (Height.mulHeight_pos _).le
      positivity
    _ = (c*A₀*max 1 h)*B^((19/25:ℝ)+26/25) := by rw [Real.rpow_add bp]; ring
    _ ≤ _ := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le bo budget)
      (Real.rpow_nonneg bp.le _) (zero_le_one.trans hD)
  exact ⟨six,hV⟩

/-- At transverse rank three or four the failed polar test gives either a
maximal linear component or a small original invariant subspace. Its first
two minima yield the required estimate on the entire original box. -/
theorem nonsingularOutput_box (hessianBound : Claim.eightVariableHessian)
    (lattice : Claim.latticeMinima) (pairCount : Claim.twoShortDirections)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n)
    (A₀ η : ℝ) (one : 1 ≤ A₀) (pos : 0 < η) :
    ∃ C > (0 : ℝ), ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n))
      (A E S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      geoForm 3 F → effective F = 8 → singularCodim F 3 → 2 ≤ B →
      shortFree F (A₀*B) → coeffHeight F ≤ A₀*B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+3 = n →
      oneBinaryOutput (geometric F) E S (baseSpace H) → (R = 3 ∨ R = 4) →
      ¬polarTest (geometric F) A S (baseSpace H) →
      spanCase F 4 ∨ CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨D,leD,budget⟩ := nonsingularOutput_heightOrLinear hessianBound K n hn A₀ one
  have hD := one.trans leD
  obtain ⟨M,hM,plane⟩ := smallHeight_twoMinimaPlane lattice K n D hD
  obtain ⟨C,hC,count⟩ := pairCount K n M η (hD.trans hM) pos
  refine ⟨C,hC,?_⟩
  intro F B H A E S R cubic eff cod big free low flag dimS output rank failed
  rcases budget F B H A E S R cubic eff cod big free low flag dimS output rank failed with linear | ⟨six,hV⟩
  · exact Or.inl linear
  right
  let V := sectionVertexSpace F H
  change 6 ≤ finrank K V at six
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have aM : A₀ ≤ M := leD.trans hM
  obtain ⟨P,sub,two,prod,weighted,last⟩ := plane V B bp.le (by omega) hV
  have normal : ¬singularCodim F 1 := by
    rintro ⟨i,hi,di⟩
    obtain ⟨j,hj,dj⟩ := cod
    have same : i=j := by exact_mod_cast hi.symm.trans hj
    omega
  apply count F H V P B cubic normal big (low.trans ?_) (sectionVertex_invariant F H ?_)
    (by omega) ?_ sub two prod weighted last
  · exact mul_le_mul aM (Real.rpow_le_rpow_of_exponent_le bo (by linarith))
      (Real.rpow_nonneg bp.le _) (zero_le_one.trans (hD.trans hM))
  · simpa only [baseSpace_finrank] using flag.2.2.1
  · exact fun v hv ↦ free v ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (le_mul_of_one_le_left bp.le one)⟩

/-- A single nonsingular output on an original hyperplane gives the target
projective estimate for every transverse rank at least three. The radius is
fixed before the cubic, its geometric flag and the height parameter. -/
theorem nonsingularOutput_projective_of_smallHeight (polarBound : Claim.eightVariablePolarTest)
    (hessianBound : Claim.eightVariableHessian) (linearBound : Claim.maximalLinearComponent)
    (sectionBound : Claim.invariantVertexSmallHeight)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧ quadricSpan F ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (H : Submodule K (Vec K n)) (A E S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3 = n ∧ 3 ≤ R ∧
        oneBinaryOutput (geometric F) E S (baseSpace H)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,hD,height⟩ := nonsingularOutput_heightOrLinear hessianBound K n hn 1 le_rfl
  obtain ⟨m,hm,sectionCount⟩ := smallInvariantSection_projective sectionBound K n D hD
  obtain ⟨p,hp,polar⟩ := polarBound K n 1 hn le_rfl
  let M := max p m
  refine ⟨M,hm.trans (le_max_right ..),?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := (polar.union ((linearBound K n).union sectionCount)) η pos
  refine ⟨C,hC,?_⟩
  rintro F cubic B big ⟨eff,quad,cod,low,free,H,A,E,S,R,flag,dimS,rank,output⟩
  have bp : 0 ≤ B := by linarith
  have smaller {t : ℝ} (le : t ≤ M) : shortFree F (t*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right le bp)⟩
  apply count F cubic B big
  by_cases test : polarTest (geometric F) A S (baseSpace H)
  · exact Or.inl ⟨eff,quad,cod,low,smaller (le_max_left ..),A,S,baseSpace H,R,flag,dimS,rank,Or.inl test⟩
  have small : ¬5 ≤ R := fun large ↦ test (normalFlag_polarTest_of_nonsingularBinary (cubic.1.map _) flag large output)
  rcases height F B H A E S R cubic eff cod big (smaller (hp.trans (le_max_left ..)))
    (by simpa only [one_mul] using low) flag dimS output (by omega) test with linear | ⟨six,hV⟩
  · exact Or.inr (Or.inl ⟨by omega,cod,linear⟩)
  have normal : ¬singularCodim F 1 := by
    rintro ⟨u,hu,du⟩
    obtain ⟨v,hv,dv⟩ := cod
    have same : u=v := by exact_mod_cast hu.symm.trans hv
    omega
  exact Or.inr (Or.inr ⟨normal,low,smaller (le_max_right ..),H,sectionVertexSpace F H,
    sectionVertex_invariant F H (by simpa only [baseSpace_finrank] using flag.2.2.1),by omega,hV⟩)

/-- The same conclusion from the direct two-direction count and the minima theorem. -/
theorem nonsingularOutput_projective (polarBound : Claim.eightVariablePolarTest)
    (hessianBound : Claim.eightVariableHessian) (linearBound : Claim.maximalLinearComponent)
    (lattice : Claim.latticeMinima) (pairCount : Claim.twoShortDirections)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧ quadricSpan F ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (H : Submodule K (Vec K n)) (A E S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3 = n ∧ 3 ≤ R ∧
        oneBinaryOutput (geometric F) E S (baseSpace H)) :=
  nonsingularOutput_projective_of_smallHeight polarBound hessianBound linearBound
    (invariantVertexSmallHeight_of_twoShortDirections lattice pairCount) K n hn

end DimensionGrowth
