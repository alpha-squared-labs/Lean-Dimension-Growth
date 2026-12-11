/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOppositeStrata
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularDeterminantOpen
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletionAverage
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSpecializationFrame

/-! The five conditions on a bad translated endpoint, counted in the original
number-field shift lattice, and the resulting masked opposite-scalar error. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SixRegular

/-- The actual small-prime shifts of geometric Hessian rank at most two
save five factors of the short scale, uniformly in the reduced cubic. -/
theorem low_shift_countAt (m : ℕ) (hm : 5≤m) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ a ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/5:ℝ)
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(4/5:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(6/5:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ (F : Poly k n), 3<ringChar k → F.IsHomogeneous 3 → geoModelAt m (geometric F) →
          ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
            let red := fun h : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ h
            let low := fun h ↦ (hessian (geometric F) (extendVec (algebraMap k (Alg k)) (red h))).rank ≤ 2
            (D.card:ℝ) ≤ a*L^n ∧ ((D.filter low).card:ℝ) ≤ a*L^(n-5) := by
  obtain ⟨c,support⟩ := hessianRankLt_complexity n 3
  obtain ⟨a,one,B₀,count⟩ := fifthScaleShiftGrid K n c
  refine ⟨a,one,B₀,?_⟩
  intro B large L I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k F char hom moving D sub red low
  have high := char.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (i : ℕ) (pos : 0 < i) (cap : i ≤ 3) : (i:Alg k)≠0 := fun eq ↦
    (cap.trans_lt high).not_ge (Nat.le_of_dvd pos ((ringChar.spec (Alg k) i).mp eq))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let T := {h | (hessian (geometric F) h).rank≤2}
  have complex : complexity T c := by simpa only [T,Nat.lt_succ_iff] using support (Alg k) (geometric F) (hom.map _)
  obtain ⟨P,⟨R,sur,val⟩,minimum,reg⟩ := moving
  have codim := (P.displacementRankCodim hm (hom.map _) R sur val minimum reg).1
  obtain ⟨allShifts,strata⟩ := count B large I J small big apart
  have few := strata T 5 complex codim
  have filtered : ((D.filter low : Finset _) : Set _) ⊆
      {h ∈ shiftPool (K:=K) n I B | geomGrid T (red h)} :=
    fun _ mem ↦ ⟨sub (Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2⟩
  simpa only [Set.ncard_coe_finset] using And.intro (allShifts.subset sub).2 (few.subset filtered).2

theorem low_shift_count (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ a ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/5:ℝ)
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(4/5:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(6/5:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ (F : Poly k n), 3<ringChar k → F.IsHomogeneous 3 → geoModel (geometric F) →
          ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
            let red := fun h : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ h
            let low := fun h ↦ (hessian (geometric F) (extendVec (algebraMap k (Alg k)) (red h))).rank ≤ 2
            (D.card:ℝ) ≤ a*L^n ∧ ((D.filter low).card:ℝ) ≤ a*L^(n-5) :=
  low_shift_countAt 6 (by decide) K n

/-- Averaging the two deleted endpoints over the actual shifts at the selected
ideals. Both the members and their hyperplane masks may vary with the prime. -/
theorem deleted_opposite_average (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 5≤n)
    (A : ℝ) (one : 1≤A) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(4/5:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(6/5:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → F.IsHomogeneous 3 → geoModel (geometric F) →
        ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)), admissibleOpen H O b →
        ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
        ∀ (W : Vec (𝓞 K) n → Vec (𝓞 K) n → ℂ),
          (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
            ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
          let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ x
          let S := {x | geomGrid O x}
          (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask S (red h) (red x)
            then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/5:ℝ))^n ≤
              C*B^((n:ℝ)-16/5) := by
  obtain ⟨a,ha,B₁,shifts⟩ := low_shift_count K n
  obtain ⟨C,B₂,cp,average⟩ := oppositeDeleted_average K n b hn A a one (zero_le_one.trans ha)
  refine ⟨C,max B₁ B₂,cp,?_⟩
  intro B large I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char hom moving H O adm D sub W wt
  obtain ⟨allShifts,few⟩ := shifts B ((le_max_left ..).trans large) I J small big apart F char hom moving D sub
  exact average B ((le_max_right ..).trans large) J big F hom H O adm D W wt allShifts few

/-- At an adapted prime the deleted opposite-scalar sum is bounded on the
actual two-endpoint mask, including conjugate or repeated boundary lines. -/
theorem tenCoordinate_deletedOpposite (K : Type) [Field K] [NumberField K] (A : ℝ) (one : 1≤A) :
    ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
      ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (F : Poly k 10), 3<ringChar k → F.IsHomogeneous 3 → geoModel (geometric F) →
      ∀ (N : Vec k 10 →ₗ[k] Vec k 2), Function.Surjective N →
      ∀ (P : Pencil k 6), P.regular →
      ∀ (D : Finset (Vec (𝓞 K) 10)), (D : Set _) ⊆ shiftPool 10 I B →
      ∀ (W : Vec (𝓞 K) 10 → Vec (𝓞 K) 10 → ℂ),
        (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
          ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
        let red := fun x : Vec (𝓞 K) 10 ↦ (Ideal.Quotient.mk J) ∘ x
        let S := {x | (P.matrix (N x)).det≠0}
        (∑ h∈D, ‖∑' x : Vec (𝓞 K) 10, W h x*(if appendMask S (red h) (red x)
          then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/5:ℝ))^10 ≤ C*B^(34/5:ℝ) := by
  obtain ⟨C,T,nonneg,bound⟩ := deleted_opposite_average K 10 19 (by decide) A one
  refine ⟨C,T,nonneg,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char hom model N onto P reg D pool W weights red S
  obtain ⟨⟨plane,adm⟩,grid⟩ := determinantOpen_original N onto P reg
  let Q := (N.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have eq : {x | geomGrid (Q ⁻¹' determinantOpen P) x}=S := Set.ext grid
  rw [←eq]
  simpa only [show ((10:ℕ):ℝ)-16/5=34/5 by norm_num] using
    bound B high I J small big apart F char hom model _ _ adm D pool W weights

end DimensionGrowth.SixRegular
