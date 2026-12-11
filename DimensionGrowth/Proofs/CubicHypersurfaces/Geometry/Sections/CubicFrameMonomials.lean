/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMixedPolar
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight

/-! Every nonzero monomial in the quotient by the vertex gives its own
product bound for the widths of the *same* short integral rows. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
namespace DimensionGrowth

/-- Multiply the cofactor bounds by the three omitted row widths.
The height uses all maximal minors, including at the finite places. -/
theorem cubicFrame_tripleHeight (K : Type) [Field K] [NumberField K] (n s : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (U : Submodule K (Vec K n)) (b : Basis (Fin s) K U) (L : Vec ℝ s)
      (G : Poly K s), G.IsHomogeneous 3 → (∀ i, 1 ≤ L i) → (∀ i, (b i : Vec K n) ∈ integralBox K n (L i)) →
      let A := Matrix.of fun i ↦ (b i : Vec K n)
      ∀ E ≥ (1:ℝ), largeCoefficients (linearPullback A.mulVecLin G) E → ∀ i j l : Fin s,
        G.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1) ≠ 0 →
        planeHeight U^3 * (L i * L j * L l) ≤ C * E * (∏ t, L t)^3 := by
  classical
  obtain ⟨D,hD,polarBound⟩ := cubicMixedPolar_width K n
  let factor := ((s*s.factorial:ℕ):ℝ)^finrank ℚ K
  let T := max 1 factor
  let C := D * T^3
  have hT : 1 ≤ T := le_max_left ..
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hT)
  refine ⟨C,hC,?_⟩
  intro U b L G hom units box A E hE size i j l nz
  let α := (pderiv l (pderiv j (pderiv i G))).coeff 0
  have nonzero : α ≠ 0 := cubicMixedPartial_ne_zero G i j l nz
  let co (t : Fin s) := cofactorWidth L t
  have unit (t) : 1 ≤ co t := Finset.one_le_prod₀ fun h _ ↦ units h
  let W := C*E*(co i*co j*co l)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hE)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (unit i) (unit j)) (unit l))
  have tuple (c : Fin s → Fin n) : integralWidth (α*(rowMinor A c)^3) W := by
    have lift (t) : frameCofactorLift A c t ∈ integralBox K n (T*co t) := by
      have v := frameCofactorLift_relativeBox A L units box c t
      exact ⟨v.1,fun h place ↦ (v.2 h place).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans (unit t)))⟩
    have pos (t) := zero_le_one.trans (one_le_mul_of_one_le_of_one_le hT (unit t))
    have bound := polarBound _ (homogeneous_linearPullback A.mulVecLin hom) _ _ _ _ (zero_le_one.trans hE)
      (pos i) (pos j) (pos l) size _ _ _ (lift i) (lift j) (lift l)
    rw [cubicMixedPolar_frameMinor] at bound
    have width : D*E*(T*co i)*(T*co j)*(T*co l) = W := by dsimp only [W,C]; ring
    rw [mul_comm α, ← width]
    exact bound
  have bound := height_of_integralWidth _ hW tuple
  change Height.mulHeight (α • (rowMinor A)^3) ≤ W at bound
  rw [Height.mulHeight_smul_eq_mulHeight _ nonzero, Height.mulHeight_pow] at bound
  have height : planeHeight U^3 ≤ W := by rw [planeHeight_eq_minors U b]; exact bound
  have pos := mul_nonneg (mul_nonneg (zero_le_one.trans (units i)) (zero_le_one.trans (units j)))
    (zero_le_one.trans (units l))
  calc
    _ ≤ W*(L i*L j*L l) := mul_le_mul_of_nonneg_right height pos
    _ = C*E*((co i*L i)*(co j*L j)*(co l*L l)) := by dsimp only [W]; ring
    _ = _ := by simp only [co,cofactorWidth_mul]; ring

/-- The frame is chosen before the quotient equation. Every occurring cubic
monomial has product of its three row widths at most C times the relative
coefficient height of its pullback, with multiplicities in the product. -/
theorem cubicMinimumFrame_monomialProducts (K : Type) [Field K] [NumberField K] (n s : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ U : Submodule K (Vec K n), finrank K U = s →
      ∃ (b : Basis (Fin s) K U) (L : Vec ℝ s), (∀ i, 1 ≤ L i) ∧
        (∀ i, (b i : Vec K n) ∈ integralBox K n (L i)) ∧
        ∀ (G : Poly K s), G.IsHomogeneous 3 → ∀ i j l : Fin s,
          G.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1) ≠ 0 →
            L i * L j * L l ≤ C * coeffHeight (linearPullback (Matrix.of fun i ↦ (b i : Vec K n)).mulVecLin G) := by
  classical
  obtain ⟨D,hD,essential⟩ := cubicFrame_tripleHeight K n s
  obtain ⟨a,ha,balance⟩ := cubicFrame_balanceCoefficients K
  obtain ⟨M,hM,minima⟩ := latticeMinima K n
  let k := (2:ℝ)^s*M
  have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM
  refine ⟨D*a*k^3,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD ha) (one_le_pow₀ hk),?_⟩
  intro U rank
  obtain ⟨basis,bounded⟩ := relativeMinimumBasis U
  let b := basis.reindex (finCongr rank)
  let L (i : Fin s) := 2*relMinimum U (i.val+1)
  have fits (i : Fin s) : (b i : Vec K n) ∈ integralBox K n (L i) := by
    simpa only [b,L,Basis.reindex_apply,finCongr_symm,finCongr_apply,Fin.val_cast] using bounded ((finCongr rank).symm i)
  have unit (i : Fin s) : 1 ≤ L i := by
    have h := relMinimum_one_le U (j := i.val+1) (by omega) (by omega)
    dsimp only [L]
    linarith
  refine ⟨b,L,unit,fits,?_⟩
  intro G hom i j l nz
  let A := Matrix.of fun i ↦ (b i : Vec K n)
  let F := linearPullback A.mulVecLin G
  obtain ⟨t,coeff⟩ := balance n F
  have scaled : linearPullback A.mulVecLin ((t:K) • G) = (t:K) • F := by simp [F,linearPullback,smul_eq_C_mul]
  have homogeneous : ((t:K) • G).IsHomogeneous 3 := by simpa only [smul_eq_C_mul] using hom.C_mul (t:K)
  have support : (((t:K) • G).coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1)) ≠ 0 := by
    simpa only [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul] using mul_ne_zero t.ne_zero nz
  have bound := essential U b L _ homogeneous unit fits (a*coeffHeight F)
    (one_le_mul_of_one_le_of_one_le ha (Height.one_le_mulHeight _)) (scaled ▸ coeff) i j l support
  have short : (∏ i, L i) ≤ k * planeHeight U := by
    have bound := (minima U).2.1
    change (∏ i : Fin (finrank K U), relMinimum U (i.val+1)) ≤ M*planeHeight U at bound
    rw [rank] at bound
    simp only [L,Finset.prod_mul_distrib,Fin.prod_const,k,mul_assoc]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  have jp : 0 < planeHeight U := Height.mulHeight_pos _
  change L i * L j * L l ≤ D*a*k^3 * coeffHeight F
  apply (mul_le_mul_iff_right₀ (pow_pos jp 3)).mp
  calc
    _ ≤ D*(a*coeffHeight F)*(∏ i, L i)^3 := bound
    _ ≤ D*(a*coeffHeight F)*(k*planeHeight U)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.prod_nonneg fun h _ ↦ zero_le_one.trans (unit h)) short 3)
      (mul_nonneg (zero_le_one.trans hD) (mul_nonneg (zero_le_one.trans ha) (Height.mulHeight_pos _).le))
    _ = _ := by rw [mul_pow]; ring

end DimensionGrowth
