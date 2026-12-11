/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryNormalRepeatedFactor
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilHighRadical
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagFactorHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryUniformSlice
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The high-multiplicity hyperplane in the original number field in the regular quotient count in
eight effective variables. Its height and the common radical height occur together, and the choice
of the uniform cutoff precedes the cubic. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- The normal and its multiplicity concern the same tangential
quotient determinant as the sharp height product. -/
def pencilHeavyNormal {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (S A : Submodule K (Vec K n)) (b : ℕ) (C : ℝ) : Prop :=
  ∃ E : PencilRadicalFrame S A b, ∃ a : Vec K n, a≠0 ∧ S≤(dotProductEquiv K _ a).ker ∧
    (pencilGramMatrix F E.J).det≠0 ∧ (linForm a)^(b-1)∣(pencilGramMatrix F E.J).det ∧
    planeHeight (dotProductEquiv K _ a).ker^(b-1)*planeHeight A^2≤
      C*coeffHeight F^b*planeHeight S^2

theorem pencilHeavyNormal_mono {K : Type} [Field K] [NumberField K] {n b : ℕ}
    {F : Poly K n} {S A : Submodule K (Vec K n)} {c C : ℝ}
    (h : pencilHeavyNormal F S A b c) (bound : c≤C) : pencilHeavyNormal F S A b C := by
  obtain ⟨E,a,na,inside,nz,dvd,height⟩ := h
  exact ⟨E,a,na,inside,nz,dvd,height.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bound (pow_nonneg (Height.mulHeight_pos _).le _)) (sq_nonneg _))⟩

/-- In ranks four and five, a large descended radical forces a
K-rational hyperplane of multiplicity at least three and four,
respectively, and gives the first inequality of (heavyflags). -/
theorem sixActive_highMultiplicity (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (nn : 0<n) (low : 4≤b) (high : b≤5) :
    ∃ C≥(1:ℝ), ∀ (F : Poly K n) (B : ℝ) (S A : Submodule K (Vec K n)), F.IsHomogeneous 3 →
      pencilCase F 6 sixActiveRadical → 1≤B → coeffHeight F≤B^(19/25:ℝ) →
      finrank K S+2=n → finrank K A+b=finrank K S →
      (∀ x∈baseSpace S, eval x (geometric F)=0) →
      baseSpace A=pencilTangentRadical (geometric F) (baseSpace S) →
      C*B^2<planeHeight A → pencilHeavyNormal F S A b C := by
  obtain ⟨c,hc,cost⟩ := pencilGramDet_height K n b (by omega) nn
  obtain ⟨m,hm,test⟩ := binaryNormal_height_or_repeatedFactor K n b low
  obtain ⟨h,hh,factors⟩ := hyperplaneFactor_height K n b
  let C := c*m*h
  have cm : 1≤c*m := one_le_mul_of_one_le_of_one_le hc hm
  have hC : 1≤C := one_le_mul_of_one_le_of_one_le cm hh
  refine ⟨C,hC,?_⟩
  intro F B S A hom model big cutoff sd ad van desc large
  have rad := pencilTangentRadical_ground_le F S A desc
  obtain ⟨E⟩ := pencilRadicalFrame_exists S A (rad.trans inf_le_left) sd ad
  let D := (pencilGramMatrix F E.J).det
  obtain ⟨nz,inv⟩ := sixActive_gramDet hom model E sd van desc
  have price := cost F E.W E.B E.J hom E.normals E.quotient (fun v x y hx hy ↦
    E.gram_pair hom rad v x y (E.tangent.le hx) (E.tangent.le hy)) nz
  rw [E.radical,E.tangent] at price
  change planeHeight A^2*coeffHeight D≤c*coeffHeight F^b*planeHeight S^2 at price
  have dh := pencilGramDet_homogeneous hom E.J
  rcases test S D sd dh inv with small | ⟨a,na,inside,dvd⟩
  · exfalso
    have dp : 0<coeffHeight D := Height.mulHeight_pos _
    have tp : 0≤coeffHeight F^b := pow_nonneg (Height.mulHeight_pos _).le _
    have ja : planeHeight A^2≤c*m*coeffHeight F^b := (mul_le_mul_iff_left₀ dp).mp (calc
      _ ≤ c*coeffHeight F^b*(m*coeffHeight D) := price.trans
        (mul_le_mul_of_nonneg_left small (mul_nonneg (zero_le_one.trans hc) tp))
      _ = _ := by ring)
    have exponent : (19/25:ℝ)*(b:ℝ)≤4 := by
      have h₁ : (b:ℝ)≤5 := by exact_mod_cast high
      linarith
    have ht : coeffHeight F^b≤B^4 := calc
      _ ≤ (B^(19/25:ℝ))^b := pow_le_pow_left₀ (Height.mulHeight_pos _).le cutoff _
      _ = B^((19/25:ℝ)*(b:ℝ)) := by rw [Real.rpow_mul (zero_le_one.trans big),Real.rpow_natCast]
      _ ≤ B^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le big exponent
      _ = _ := Real.rpow_natCast ..
    have leC : c*m≤C := le_mul_of_one_le_right (zero_le_one.trans cm) hh
    have bound := ja.trans (mul_le_mul (leC.trans (by nlinarith [sq_nonneg (C-1)] : C≤C^2)) ht tp (sq_nonneg C))
    have pos : 0≤C*B^2 := mul_nonneg (zero_le_one.trans hC) (sq_nonneg B)
    have strict := pow_lt_pow_left₀ large pos (by decide : 2≠0)
    nlinarith only [bound,strict]
  · have factor := factors a D (b-1) na nz dh.totalDegree_le dvd
    refine ⟨E,a,na,inside,nz,dvd,?_⟩
    rw [planeHeight_dotKernel a na]
    calc
      _ ≤ (h*coeffHeight D)*planeHeight A^2 := mul_le_mul_of_nonneg_right factor (sq_nonneg _)
      _ = h*(planeHeight A^2*coeffHeight D) := by ring
      _ ≤ h*(c*coeffHeight F^b*planeHeight S^2) := mul_le_mul_of_nonneg_left price (zero_le_one.trans hh)
      _ ≤ C*coeffHeight F^b*planeHeight S^2 := by
        rw [show h*(c*coeffHeight F^b*planeHeight S^2)=c*h*coeffHeight F^b*planeHeight S^2 by ring]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Height.mulHeight_pos _).le _)
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hc) hm) (zero_le_one.trans hh)

/-- Only the two rank-specific high-multiplicity flags remain in the
original counting problem. The height budget is fixed independently of
the additional lower cutoff chosen for the next counting argument. -/
abbrev sixActiveHeavyNormalCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
      ∀ J≥(1:ℝ), ∃ c≥(1:ℝ), ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ pencilCase F 6 sixActiveRadical ∧
        coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ∃ S A : Submodule K (Vec K n),
        finrank K S+2=n ∧ (∀ x∈baseSpace S, eval x (geometric F)=0) ∧
        (∀ U : Submodule (Alg K) (Vec (Alg K) n), n≤finrank (Alg K) U+2 →
          (∀ x∈U, eval x (geometric F)=0) → U=baseSpace S) ∧
        baseSpace A=pencilTangentRadical (geometric F) (baseSpace S) ∧
        kernelSpace F≤A ∧ (A : Set _)⊆singularCone F ∧ c*B^2<planeHeight A ∧
        ∃ b : ℕ, (b=4 ∨ b=5) ∧ finrank K A+b=finrank K S ∧ pencilHeavyNormal F S A b J)

/-- The positive-radical branch follows from counts on the two high-multiplicity normal flags. -/
theorem sixActive_of_heavyNormal
    (remaining : sixActiveHeavyNormalCount) : sixActiveHighRadicalCount := by
  intro K _ _ n hn top
  obtain ⟨c₄,h₄,rank₄⟩ := sixActive_highMultiplicity K n 4 (by omega) (by decide) (by decide)
  obtain ⟨c₅,h₅,rank₅⟩ := sixActive_highMultiplicity K n 5 (by omega) (by decide) (by decide)
  let J := max c₄ c₅
  have hJ : 1≤J := h₄.trans (le_max_left ..)
  obtain ⟨c,hc,M,hM,count⟩ := remaining K n hn top J hJ
  let C := max c J
  refine ⟨C,hc.trans (le_max_left ..),M,hM,?_⟩
  intro η pos
  obtain ⟨D,hD,bound⟩ := count η pos
  refine ⟨D,hD,?_⟩
  rintro F geo B big ⟨model,coeff,free,S,A,sd,van,unique,desc,vertices,sing,dims,large⟩
  apply bound F geo B big
  have above {u : ℝ} (le : u≤C) : u*B^2<planeHeight A :=
    (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans_lt large
  refine ⟨model,coeff,free,S,A,sd,van,unique,desc,vertices,sing,above (le_max_left ..),?_⟩
  rcases dims with one|two
  · have rank : finrank K A+5=finrank K S := by omega
    exact ⟨5,Or.inr rfl,rank,pencilHeavyNormal_mono (rank₅ F B S A geo.1 model (by linarith) coeff sd rank
      van desc (above ((le_max_right c₄ c₅).trans (le_max_right c J)))) (le_max_right ..)⟩
  · have rank : finrank K A+4=finrank K S := by omega
    exact ⟨4,Or.inl rfl,rank,pencilHeavyNormal_mono (rank₄ F B S A geo.1 model (by linarith) coeff sd rank
      van desc (above ((le_max_left c₄ c₅).trans (le_max_right c J)))) (le_max_left ..)⟩

theorem eightRegularQuotient_of_heavyNormal (six : Claim.sixVariableRegularPencil)
    (low : Claim.lowDimensionalCubics) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (flag : Claim.divisibilityOnFlag) (lin : Claim.resultantCount)
    (boxes : Claim.boxesAndGrid)
    (remaining : sixActiveHeavyNormalCount) : Claim.eightVariableRegularQuotient :=
  eightRegularQuotient_of_highRadical six low strong ind flag lin boxes (sixActive_of_heavyNormal remaining)

end DimensionGrowth
