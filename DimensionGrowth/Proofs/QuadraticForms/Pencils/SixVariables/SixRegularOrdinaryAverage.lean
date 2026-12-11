/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOrdinaryData
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOppositeRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOppositeEndpoints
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
open DimensionGrowth.MovingEightPair (ordinaryAverage)
namespace DimensionGrowth.SixRegular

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
      geoForm 3 G → effective G=8 → geoModel (geometric G) →
      ∀ (N : Vec k 10 →ₗ[k] Vec k 2), Function.Surjective N →
      ∀ (P : Pencil k 6), P.regular →
      let S := {x | (P.matrix (N x)).det≠0}
      fitsFifth (n:=10) (fun z ↦ if front z∈vertex G then 0 else scalarPiece ψ G S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C d →
      let Q := (N.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
      ordinaryAverage F I J B A U (Q ⁻¹' determinantOpen P) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,one,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨c,opposite⟩ := original_fitsFifth 10
  obtain ⟨a,ha,T₁,count⟩ := low_shift_count K 10
  let M := max 0 C+2
  have hM : 1≤M := by dsimp only [M]; linarith [le_max_left 0 C]
  obtain ⟨U,T₂,positive,avg⟩ := fifthScale_ordinaryOpenCutoff
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) K 10 (max 19 d) c (by decide)
    basis u w hw A a M one (zero_le_one.trans ha) hM
  refine ⟨A,one,U,max 2 (max T₁ T₂),positive,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F ψ nt char G geo eff moving N onto P reg S first Q
  have pos : 0<B := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ((le_max_left ..).trans high)
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos pos _
  have vol : t^finrank ℚ K=B := Real.rpow_inv_natCast_pow pos.le finrank_pos.ne'
  let W := cutoffProduct (m:=10) basis u t
  obtain ⟨finite,inner,outer⟩ := cut 10 t ht
  rw [vol] at inner outer
  let O := Q ⁻¹' determinantOpen P
  obtain ⟨⟨plane,adm⟩,grid⟩ := determinantOpen_original N onto P reg
  have mask : {x | geomGrid O x}=S := Set.ext grid
  have adm' : admissibleOpen plane O (max 19 d) := by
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
    simpa only [vtx] using first.enlarge (le_max_right 19 d)
  · simpa only [vtx] using opposite k G ψ char geo nt eff moving

end DimensionGrowth.SixRegular
