/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOrdinaryData
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightEndpointShifts
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightAdmissibleOpen
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The physical cost of the two moving-pencil endpoints, and recovery
of the ordinary finite correlations on the original number-field grid. -/
public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth.MovingEightPair

/-- At an adapted prime the deleted opposite-scalar sum is bounded on the
actual two-endpoint mask, including conjugate or repeated boundary lines. -/
theorem tenCoordinate_deletedOpposite (K : Type) [Field K] [NumberField K] (A : ℝ) (one : 1≤A) :
    ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
      ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (F : Poly k 10), 3<ringChar k → F.IsHomogeneous 3 → movingEight (geometric F) →
      ∀ (L : Vec k 10 →ₗ[k] Vec k 8), Function.Surjective L →
      ∀ (P : Pencil k 2), P.regular → ∀ (H : Poly k 2), H.IsHomogeneous 2 → H≠0 →
      ∀ (D : Finset (Vec (𝓞 K) 10)), (D : Set _) ⊆ shiftPool 10 I B →
      ∀ (W : Vec (𝓞 K) 10 → Vec (𝓞 K) 10 → ℂ),
        (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
          ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
        let red := fun x : Vec (𝓞 K) 10 ↦ (Ideal.Quotient.mk J) ∘ x
        let S := {x | onOpen P H (back (m:=3) (L x))}
        (∑ h∈D, ‖∑' x : Vec (𝓞 K) 10, W h x*(if appendMask S (red h) (red x)
          then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/5:ℝ))^10 ≤ C*B^(34/5:ℝ) := by
  obtain ⟨C,T,nonneg,bound⟩ := MovingEightOpposite.deleted_opposite_average K 10 23 (by decide) A one
  refine ⟨C,T,nonneg,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char hom model L onto P reg H hH nonzero D pool W weights red S
  obtain ⟨adm,grid⟩ := endpointOpen_original L onto P reg H hH nonzero
  let Q := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have eq : {x | geomGrid (Q ⁻¹' endpointOpen P H) x}=S := Set.ext grid
  rw [←eq]
  simpa only [show ((10:ℕ):ℝ)-16/5=34/5 by norm_num] using
    bound B high I J small big apart F char hom model _ _ adm D pool W weights

/-- The only local estimate needed to construct the ordinary average on
this open is the full nonopposite table. All archimedean constants and
both cutoffs are uniform in the cubic, the adapted frame and the primes. -/
theorem tenCoordinate_ordinary_of_nonopposite (K : Type) [Field K] [NumberField K] (d : ℕ) (C : ℝ) :
    ∃ A ≥ (1:ℝ), ∃ U B₀ : ℝ, 0≤U ∧ ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
      ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (F : Poly (𝓞 K) 10) (ψ : AddChar k ℂ), ψ≠1 → 3<ringChar k →
      let G := map (Ideal.Quotient.mk J) F
      geoForm 3 G → effective G=8 → movingEight (geometric G) →
      ∀ (L : Vec k 10 →ₗ[k] Vec k 8), Function.Surjective L →
      ∀ (P : Pencil k 2), P.regular → ∀ (H : Poly k 2), H.IsHomogeneous 2 → H≠0 →
      let S := {x | onOpen P H (back (m:=3) (L x))}
      fitsFifth (n:=10) (fun z ↦ scalarPiece ψ G S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C d →
      let Q := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
      ordinaryAverage F I J B A U (Q ⁻¹' endpointOpen P H) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,one,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨c,opposite⟩ := MovingEightOpposite.original_fitsFifth 10
  obtain ⟨a,ha,T₁,count⟩ := MovingEightOpposite.low_shift_count K 10
  let M := max 0 C+2
  have hM : 1≤M := by dsimp only [M]; linarith [le_max_left 0 C]
  obtain ⟨U,T₂,positive,avg⟩ := fifthScale_ordinaryOpenCutoff
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) K 10 (max 23 d) c (by decide)
    basis u w hw A a M one (zero_le_one.trans ha) hM
  refine ⟨A,one,U,max 2 (max T₁ T₂),positive,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F ψ nt char G geo eff moving L onto P reg H hH nz S first Q
  have pos : 0<B := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ((le_max_left ..).trans high)
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos pos _
  have vol : t^finrank ℚ K=B := Real.rpow_inv_natCast_pow pos.le finrank_pos.ne'
  let W := cutoffProduct (m:=10) basis u t
  obtain ⟨finite,inner,outer⟩ := cut 10 t ht
  rw [vol] at inner outer
  let O := Q ⁻¹' endpointOpen P H
  let plane := baseSpace ((coordinateHyperplane k (5:Fin 8)).comap L)
  obtain ⟨adm,grid⟩ := endpointOpen_original L onto P reg H hH nz
  have mask : {x | geomGrid O x}=S := Set.ext grid
  have adm' : admissibleOpen plane O (max 23 d) := by
    obtain ⟨complex,planes,mark,len,dims,eq,stable⟩ := adm
    exact ⟨complex.enlarge (le_max_left ..),planes,mark,len.trans (le_max_left ..),dims,eq,stable⟩
  have time := (le_max_right ..).trans high
  obtain ⟨f,values,support,_,off⟩ := avg B ((le_max_right ..).trans time) t ht vol finite outer
    I J small big apart ψ nt F geo.1 plane O adm'
  let ι := algebraMap k (Alg k)
  let V := extendVec ι '' vertex G
  have vtx (h : Vec k 10) : geomGrid V h ↔ h∈vertex G := by
    change extendVec ι h∈extendVec ι '' vertex G ↔ _
    constructor
    · rintro ⟨y,hy,eq⟩
      have same : y=h := funext fun i ↦ ι.injective (congrFun eq i)
      exact same ▸ hy
    · exact fun mem ↦ ⟨h,mem,rfl⟩
  refine ⟨W,f,cutoffProduct_unit basis (fun z ↦ (hw z).2) t,values,fun x hit ↦ ?_,support,?_⟩
  · rw [values,show cutoffProduct basis u t x=1 from inner x hit,one_mul]
  intro D pool away
  obtain ⟨allShifts,few⟩ := count B ((le_max_left ..).trans time) I J small big apart G char geo.1 moving D pool
  apply off V D (fun h hh i ↦ ⟨(pool hh).1 i,(pool hh).2.1 i,
    fun v ↦ ((pool hh).2.2 i v).trans (le_mul_of_one_le_left pos.le hM)⟩)
    (fun h hh hit ↦ away h hh ((vtx _).mp hit)) allShifts few C 2 (by simp [M])
  · rw [mask]
    exact (first.enlarge (le_max_right ..)).of_norm_le fun z ↦ by
      by_cases hit : geomGrid V (front z)
      · simp only [hit,ite_true,norm_zero,norm_nonneg]
      · rw [ite_eq_right hit]
  · simpa only [vtx] using opposite k G ψ char geo nt eff moving

end DimensionGrowth.MovingEightPair
