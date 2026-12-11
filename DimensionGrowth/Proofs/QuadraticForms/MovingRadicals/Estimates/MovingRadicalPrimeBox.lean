/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPrimeDiagonal
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOppositeRows
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleOpenBox
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.OrdinaryOpenCutoff
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! In the original coordinates of the count for pencils with moving radicals, both scalar pieces, the
single transform and the endpoint deletion use the same reduced cubic. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.MovingRadical

/-- The original endpoint data consumed by the two-prime argument.
The same marked open occurs in the single transform and in the two
nonopposite endpoint tests. -/
@[expose] def originalRows {k : Type} [Field k] [Fintype k] {n : ℕ}
    (N r f b C : ℕ) (G : Poly k n) : Prop :=
  ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),
    admissibleOpen H O b ∧ codimAtLeast {h | (hessian (geometric G) h).rank≤2} 5 ∧
    ∀ ψ : AddChar k ℂ, ψ≠1 →
      (∀ l,let T := singleFT ψ (centered G {x | geomGrid O x}) l
        (¬(∀ v∈vertex G,dot l v=0) → T=0) ∧
        ‖T‖≤residueSize k^((n-(N+2):ℕ)+((N:ℝ)+(if 0<f then 1 else 2)-r/2))) ∧
      fitsFifth (fun z ↦ if front z∈vertex G then 0 else scalarPiece ψ G {x | geomGrid O x}
        (fun _ _ a t ↦ a*t*(a+t)≠0) (front z) (back z)) C b ∧
      fitsFifth (fun z ↦ if front z∈vertex G then 0 else scalarPiece ψ G Set.univ
        (fun _ _ a t ↦ t≠0 ∧ a= -t) (front z) (back z)) 2 b

/-- The original number-field box at the two fifth-scale primes. At least
ten effective variables pay for all reduced vertex shifts. At effective
dimension nine, on the low-coefficient short-free box, only zero remains. -/
theorem primeBox_of_budget (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K] (n N r f b C : ℕ) (ten : 10≤n)
    (seven : 7≤N) (moving : r+f<N) (empty : f=0 → N+8≤3*r) (active : 0<f → N+2≤3*r) (fit : N+2≤n)
    (D : ℝ) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → effective G=N+2 → originalRows N r f b C G →
        let g := map (algebraMap (𝓞 K) K) F
        (N=7 → largeCoefficients g (D*B^(19/25:ℝ)) ∧ shortFree g (D*B)) →
        CardBound (zeroBox g B) (c*B^((n:ℝ)-2)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,one,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨s,hess⟩ := hessianRankLt_complexity n 3
  obtain ⟨a,ha,T₀,count⟩ := fifthScaleShiftGrid K n s
  let M : ℝ := C+2
  have room : 1≤M := by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) C]
  obtain ⟨U,T₁,up,average⟩ := fifthScale_ordinaryOpenCutoff budget
    K n b b (by omega) basis u w hw A a M one (zero_le_one.trans ha) room
  obtain ⟨V,vp,T₂,diagonal⟩ := primeDiagonal (K:=K) n N r f seven moving empty active fit basis u w hw A one
  obtain ⟨c,cp,T₃,finish⟩ := fifthScaleOpenBox_of_diagonal K n b (by omega) A U V one up vp
  obtain ⟨T₄,nonvertex⟩ := shiftPool_nonvertex K n D oneD
  refine ⟨c,cp,max (max T₀ T₁) (max (max T₂ T₃) (max T₄ 1)),?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F hom nz G geo eff data g short
  obtain ⟨H,O,adm,low,rows⟩ := data
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp early
  obtain ⟨middle,last⟩ := max_le_iff.mp late
  obtain ⟨d₂,d₃⟩ := max_le_iff.mp middle
  obtain ⟨d₄,bo⟩ := max_le_iff.mp last
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos (zero_lt_one.trans_le bo) _
  have vol : t^finrank ℚ K=B := Real.rpow_inv_natCast_pow (zero_le_one.trans bo) finrank_pos.ne'
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [vol] at inner outer
  obtain ⟨f,values,supp,_,off⟩ := average B d₁ t ht vol finite outer I J small big apart.symm ψ nt F geo.1 H O adm
  obtain ⟨single,ordinary,opposite⟩ := rows ψ nt
  have moment := diagonal B d₂ t ht vol I J small big apart G {x | geomGrid O x} eff ψ nt single
    f values (fun x hx ↦ ⟨fun i ↦ (supp x hx i).1,fun i ↦ (supp x hx i).2⟩)
  have vertexShifts : 10≤effective G ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n I B,
      (Ideal.Quotient.mk J) ∘ h ∈ vertex G → h=0) := by
    by_cases nine : N=7
    · obtain ⟨coeff,free⟩ := short nine
      refine Or.inr ⟨ten,?_⟩
      intro h pool closed
      by_contra ne
      have survives := nonvertex B d₄ F (hom.map _) coeff free I small J big apart.symm h pool ne
      rw [shiftIntegralPolar_map] at survives
      exact survives (by simpa only [vertex,Set.mem_ofPred_eq,polar,shiftIntegralPolar,smul_eq_C_mul] using closed)
    · exact Or.inl (by omega)
  apply finish B d₃ I J small big apart F hom nz geo vertexShifts H O adm (cutoffProduct (m:=n) basis u t)
    f (cutoffProduct_unit basis (fun z ↦ (hw z).2) t) values
    (fun x box ↦ by rw [values,show cutoffProduct basis u t x=1 from inner x box,one_mul]) supp moment
  intro E pool away
  let ι := algebraMap k (Alg k)
  let Z := {h | (hessian (geometric G) h).rank≤2}
  have cz : complexity Z s := by simpa only [Z,Nat.lt_succ_iff] using hess (Alg k) (geometric G) (geo.1.map ι)
  obtain ⟨allShifts,strata⟩ := count B d₀ I J small big apart.symm
  have few := strata Z 5 cz low
  let red := fun h : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ h
  have incl : ((E.filter (fun h ↦ (hessian (geometric G) (extendVec ι (red h))).rank ≤ 2) : Finset _) : Set _) ⊆
      {h∈shiftPool (K:=K) n I B | geomGrid Z (red h)} :=
    fun _ hh ↦ ⟨pool (Finset.mem_filter.mp hh).1,(Finset.mem_filter.mp hh).2⟩
  let Y := extendVec ι '' vertex G
  have vtx (h : Vec k n) : geomGrid Y h ↔ h∈vertex G := by
    constructor
    · rintro ⟨z,hz,eq⟩
      exact (show z=h from funext fun j ↦ ι.injective (congrFun eq j)) ▸ hz
    · exact fun hz ↦ ⟨h,hz,rfl⟩
  apply off Y E (fun h hh j ↦ ⟨(pool hh).1 j,(pool hh).2.1 j,
    fun v ↦ ((pool hh).2.2 j v).trans (le_mul_of_one_le_left (zero_le_one.trans bo) room)⟩)
    (fun h hh hit ↦ away h hh ((vtx _).mp hit))
    (by simpa only [Set.ncard_coe_finset] using (allShifts.subset pool).2)
    (by simpa only [Set.ncard_coe_finset,geomGrid,Z,red,G,Set.mem_ofPred_eq] using (few.subset incl).2) C 2 (by simp [M])
  · simpa only [vtx] using ordinary
  · simpa only [vtx] using opposite

/-- The original-box estimate with the arithmetic displacement budget on the trace-dual lattice. -/
theorem primeBox (K : Type) [Field K] [NumberField K] (n N r f b C : ℕ) (ten : 10≤n)
    (seven : 7≤N) (moving : r+f<N) (empty : f=0 → N+8≤3*r) (active : 0<f → N+2≤3*r) (fit : N+2≤n)
    (D : ℝ) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → effective G=N+2 → originalRows N r f b C G →
        let g := map (algebraMap (𝓞 K) K) F
        (N=7 → largeCoefficients g (D*B^(19/25:ℝ)) ∧ shortFree g (D*B)) →
        CardBound (zeroBox g B) (c*B^((n:ℝ)-2)) :=
  primeBox_of_budget (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) K n N r f b C
    ten seven moving empty active fit D oneD

end DimensionGrowth.MovingRadical
