/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryPrimeBox
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels

/-! The original projective height in the count for a large ternary quadratic block. The
arithmetic input concerns only the ternary block over the ground residue field. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical Pointwise
namespace DimensionGrowth

theorem ternaryBlock_scale {k : Type} [Field k] {n m : ℕ} {F : Poly k n} {a : k}
    {binary : Bool} (nz : a ≠ 0) (shape : ternaryBlock F m binary) : ternaryBlock (a • F) m binary := by
  obtain ⟨M,B,c,sym,det,bh,ch,rank,only,L,onto,form⟩ := shape
  let cut := (aeval (![0,X (0 : Fin 2),X (1 : Fin 2)] : Fin 3 → Poly k 2) : Poly k 3 →ₐ[k] Poly k 2)
  have preserved : Submodule.span k (Set.range (fun i ↦ cut (a • B i))) =
      Submodule.span k (Set.range (fun i ↦ cut (B i))) := by
    simp only [map_smul,Set.range_smul,Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr nz)]
  refine ⟨a • M,(fun i ↦ a • B i),a • c,sym.smul _,?_,
    fun i ↦ by simpa only [smul_eq_C_mul] using (bh i).C_mul a,
    by simpa only [smul_eq_C_mul] using ch.C_mul a,?_,?_,L,onto,?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ nz) det
  · change 2 ≤ finrank k (Submodule.span k (Set.range (fun i ↦ cut (a • B i))))
    rw [preserved]
    exact rank
  · intro enabled i t
    simp only [smul_eq_C_mul,map_mul,eval_C,only enabled i t]
  intro x
  rw [smul_eq_C_mul,map_mul,eval_C,form]
  change _ = (L x).2 0 * ((L x).1 ⬝ᵥ (a • M) *ᵥ (L x).1) +
    (fun i ↦ eval (L x).2 (a • B i)) ⬝ᵥ (L x).1 + eval (L x).2 (a • c)
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,smul_eq_C_mul,map_mul,eval_C]
  rw [show (fun i ↦ a * eval (L x).2 (B i)) = a • (fun i ↦ eval (L x).2 (B i)) from rfl,
    smul_dotProduct,smul_eq_mul]
  change a * ((L x).2 0 * ((L x).1 ⬝ᵥ M *ᵥ (L x).1) +
    (fun i ↦ eval (L x).2 (B i)) ⬝ᵥ (L x).1 + eval (L x).2 c) = _
  ring

/-- Only the preservation of the displayed ternary form at an odd residue map
is required of the original-coordinate frame. -/
@[expose] def largeTernaryShapeCertificate (K : Type) [Field K] [NumberField K] (m n : ℕ) : Prop :=
  ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
    (∀ i, integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
    geoForm 3 g → effective g = m+3 → ternaryBlock g m false →
    ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
      ∀ (k : Type) [Field k] [NeZero (2:k)] (ρ : 𝓞 K →+* k), ρ z ≠ 0 → ternaryBlock (map ρ F) m false

/-- The simultaneous certificate for the family, including geometric
irreducibility, effective rank and the odd-characteristic requirement. -/
theorem largeTernary_reduction_of_shapeCertificate (K : Type) [Field K] [NumberField K] (m n : ℕ)
    (cert : largeTernaryShapeCertificate K m n) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → (effective g = m+3 ∧ ternaryBlock g m false) →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z ≠ 0 →
          geoForm 3 (map ρ F) ∧ effective (map ρ F) = m+3 ∧ ternaryBlock (map ρ F) m false := by
  obtain ⟨d,shape⟩ := cert
  obtain ⟨e,geom⟩ := cubicGeometry_reductionCertificate K n
  obtain ⟨h,irr⟩ := otherPrime_reductionCertificate K n 3 (by decide)
  refine ⟨finrank ℚ K+d+e+h,?_⟩
  rintro F T big hom width g geo ⟨eff,branch⟩
  obtain ⟨w,nw,sw,keep⟩ := shape F T big hom width geo eff branch
  obtain ⟨v,nv,sv,rank⟩ := geom F T big hom.totalDegree_le (fun i _ ↦ width i)
  have ng : g ≠ 0 := fun van ↦ geo.2.ne_zero (by rw [van]; exact map_zero _)
  have degree := hom.totalDegree (fun van ↦ ng (by simp [g,van]))
  obtain ⟨u,nu,su,reduced⟩ := (irr T F big degree geo.2
    (fun i _ ↦ by simpa only [g,coeff_map] using width i)).1
  have pos : 0 ≤ T := by linarith
  have two : ((Ideal.span {(2:𝓞 K)}).absNorm : ℝ) ≤ T^(finrank ℚ K) := by
    change (((Ideal.span {((2:ℕ):𝓞 K)}).absNorm:ℕ):ℝ) ≤ _
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by norm_num) big _
  refine ⟨2*w*v*u,mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nw) nv) nu,?_,?_⟩
  · simp only [← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    gcongr
  intro k _ ρ good
  simp only [map_mul,map_ofNat,mul_ne_zero_iff] at good
  let : NeZero (2:k) := ⟨good.1.1.1⟩
  exact ⟨⟨hom.map ρ,(reduced k ρ good.2).2⟩,((rank k ρ good.1.2).1).trans eff,keep k ρ good.1.1.2⟩

/-- Projective counting over a fixed number field in a single width. The
coefficient and vertex dependence has been removed at every height B ≥ 2. -/
theorem largeTernary_sharp_of_shapeCertificate (K : Type) [Field K] [NumberField K] (m n : ℕ)
    (wide : 7 ≤ m) (fit : m+3 ≤ n) (cert : largeTernaryShapeCertificate K m n)
    (good : Claim.goodReduction := goodReduction_of_primeIdealEstimates numberFieldPrimeEstimates)
    (budget : Claim.arithmeticDisplacementBudget := arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved)
    (rowsAt : LargeTernaryArithmeticRows m n := largeTernary_residueRows m n wide) :
    sharp K n (fun F _ ↦ effective F = m+3 ∧ ternaryBlock F m false) := by
  obtain ⟨p,c,pos,B₀,box⟩ := largeTernary_primeBox K m n wide fit rowsAt budget
  apply sharp_of_scaledIntegralBoxes K n (fun F ↦ effective F = m+3 ∧ ternaryBlock F m false)
  · rintro F a _ nz ⟨eff,model⟩
    exact ⟨(congrArg (fun V : Submodule K (Poly K n) ↦ finrank K V) (scaled_partialSpan F id a nz)).trans eff,
      ternaryBlock_scale nz model⟩
  apply cubicIntegralBox_of_residueEstimate good
    K n p (fun _ _ F ↦ effective F = m+3 ∧ ternaryBlock F m false) (4/5) (6/5)
    (by norm_num) (by norm_num) (largeTernary_reduction_of_shapeCertificate K m n cert)
  refine ⟨c,pos,B₀,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  rintro F hom nz char G geo ⟨eff,branch⟩
  exact box B high I J small big apart F hom nz char geo eff branch

/-- For a fixed ambient dimension, only finitely many widths enter `Claim.largeTernaryBlock`. -/
theorem largeTernaryBlock_of_shapeCertificates
    (cert : ∀ (K : Type) [Field K] [NumberField K] (m n : ℕ), 7 ≤ m → m+3 ≤ n → largeTernaryShapeCertificate K m n)
    (good : Claim.goodReduction := goodReduction_of_primeIdealEstimates numberFieldPrimeEstimates)
    (budget : Claim.arithmeticDisplacementBudget := arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved)
    (rowsAt : ∀ m n, 7 ≤ m → LargeTernaryArithmeticRows m n := largeTernary_residueRows) :
    Claim.largeTernaryBlock := by
  intro K _ _ n
  let widths := (Finset.range (n+1)).filter (fun m ↦ 7 ≤ m ∧ m+3 ≤ n)
  have atWidth (i : widths) := largeTernary_sharp_of_shapeCertificate K i.val n
    (Finset.mem_filter.mp i.property).2.1 (Finset.mem_filter.mp i.property).2.2
    (cert K i.val n (Finset.mem_filter.mp i.property).2.1 (Finset.mem_filter.mp i.property).2.2)
    good budget (rowsAt i.val n (Finset.mem_filter.mp i.property).2.1)
  choose C positive count using atWidth
  let total := ∑ i : widths, C i
  have nonneg : 0 ≤ total := Finset.sum_nonneg fun i _ ↦ (positive i).le
  refine ⟨total+1,by linarith,?_⟩
  rintro F geo B two ⟨m,wide,eff,branch⟩
  have fit := eff ▸ effective_le_variables F
  let i : widths := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),wide,fit⟩⟩
  have bound : C i ≤ total := Finset.single_le_sum (fun j _ ↦ (positive j).le) (Finset.mem_univ i)
  exact (count i F geo B two ⟨eff,branch⟩).weaken (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by linarith) _))

end DimensionGrowth
