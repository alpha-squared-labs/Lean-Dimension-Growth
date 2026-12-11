/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeAveraging
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Counts of the actual small-prime displacements after reduction at the
large prime. A locus of codimension j saves j factors of the short scale. -/

public noncomputable section
open NumberField Module
open scoped Classical
namespace DimensionGrowth

theorem twoPrimeScaleShiftGrid (θ s t : ℝ) (short : 0≤θ) (balance : θ+s=1) (product : s+t=2) (K : Type) [Field K] [NumberField K] (n b : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)) (_small : P ∈ primeDyad K (B^s)) (big : Q ∈ primeDyad K (B^t)),
        Q≠P →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        CardBound (shiftPool (K:=K) n P B) (C*L^n) ∧
          ∀ (S : Set (Vec (Alg (𝓞 K ⧸ Q)) n)) (j : ℕ), complexity S b → codimAtLeast S j →
            CardBound {h ∈ shiftPool (K:=K) n P B | geomGrid S ((Ideal.Quotient.mk Q) ∘ h)} (C*L^(n-j)) := by
  obtain ⟨c,grid⟩ := constructibleGrid_bound b n
  let a := max 1 c
  let d := finrank ℚ K
  let v := (3:ℝ)^d
  have va : 1 ≤ v := one_le_pow₀ (by norm_num)
  have ao : 1 ≤ a := le_max_left ..
  refine ⟨a*v^n,one_le_mul_of_one_le_of_one_le ao (one_le_pow₀ va),max 2 ((2:ℝ)^d+1),?_⟩
  intro B high L P Q small big distinct
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let k := 𝓞 K ⧸ Q
  let ι := algebraMap k (Alg k)
  let ρ := ι.comp (Ideal.Quotient.mk Q)
  obtain ⟨two,apart⟩ := max_le_iff.mp high
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1 ≤ L := Real.one_le_rpow bo short
  have normpos : 0 < (P.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le small.2.2.1
  have width : B/P.absNorm ≤ L := (div_le_iff₀ normpos).mpr <| calc
    B = L*B^s := by dsimp only [L]; rw [←Real.rpow_add bp,balance,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left small.2.2.1 (zero_le_one.trans lo)
  have room : (2:ℝ)^d*B < (P.absNorm:ℝ)*Q.absNorm := calc
    _ < B*B := mul_lt_mul_of_pos_right (by linarith) bp
    _ = B^s*B^t := by rw [←Real.rpow_add bp,product,Real.rpow_two,pow_two]
    _ ≤ _ := mul_le_mul small.2.2.1 big.2.2.1 (Real.rpow_nonneg bp.le _) normpos.le
  have factor : v^n ≤ a*v^n := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans va) _) ao
  refine ⟨(shiftPool_count n small.1 bp.le lo width).weaken
    (mul_le_mul_of_nonneg_right factor (pow_nonneg (zero_le_one.trans lo) _)),?_⟩
  intro S j complex dim
  have side : CardBound {x : 𝓞 K | x∈P ∧ integralWidth (x:K) B} (v*L) := by
    simpa [v,d] using (idealCosetWidth_card P small.1 0 B bp.le).weaken
      (mul_le_mul_of_nonneg_left (max_le lo width) (by positivity))
  let T := side.1.toFinset
  let G : Fin n → Finset (Alg k) := fun _ ↦ T.image ρ
  let m := max 1 T.card
  have size : (m:ℝ) ≤ v*L := by
    dsimp only [m]
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le va lo) (by simpa only [T,←Set.ncard_eq_toFinset_card] using side.2)
  have dimension : dimAtMost S (n-j:ℕ) := by
    rcases dim with empty | ⟨_,le⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le S le
  have cls := grid (Alg k) S G (n-j) m (le_max_left ..) complex dimension
    (fun _ ↦ Finset.card_image_le.trans (le_max_right ..))
  let z (h : Vec (𝓞 K) n) : Vec (Alg k) n := ρ ∘ h
  let X := {h ∈ shiftPool (K:=K) n P B | geomGrid S ((Ideal.Quotient.mk Q) ∘ h)}
  have maps : Set.MapsTo z X (S ∩ gridSet G) := fun h hh ↦ ⟨hh.2,fun i ↦
    Finset.mem_image_of_mem ρ (side.1.mem_toFinset.mpr ⟨hh.1.1 i,hh.1.2.1 i,hh.1.2.2 i⟩)⟩
  have inj : Set.InjOn z X := by
    intro x hx y hy eq
    funext i
    apply reduction_injective_on_coset P Q 0 bp.le (Ideal.isCoprime_of_isMaximal distinct.symm) room
    · exact ⟨by simpa using hx.1.1 i,hx.1.2.1 i,hx.1.2.2 i⟩
    · exact ⟨by simpa using hy.1.1 i,hy.1.2.1 i,hy.1.2.2 i⟩
    · exact ι.injective (congrFun eq i)
  refine ⟨Set.Finite.of_injOn maps inj cls.1,((Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn z maps inj cls.1)).trans
    cls.2).trans ?_⟩
  calc c*(m:ℝ)^(n-j) ≤ a*(v*L)^(n-j) := mul_le_mul (le_max_right ..)
         (pow_le_pow_left₀ (Nat.cast_nonneg _) size _) (by positivity) (zero_le_one.trans ao)
       _ ≤ a*v^n*L^(n-j) := by
         rw [mul_pow,←mul_assoc]
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
           (pow_le_pow_right₀ va (Nat.sub_le ..)) (zero_le_one.trans ao)) (pow_nonneg (zero_le_one.trans lo) _)

theorem fifthScaleShiftGrid (K : Type) [Field K] [NumberField K] (n b : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      let L := B^(1/5:ℝ)
      ∀ (P Q : Ideal (𝓞 K)) (small : P ∈ primeDyad K (B^(4/5:ℝ))) (big : Q ∈ primeDyad K (B^(6/5:ℝ))),
        Q≠P →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        CardBound (shiftPool (K:=K) n P B) (C*L^n) ∧
          ∀ (S : Set (Vec (Alg (𝓞 K ⧸ Q)) n)) (j : ℕ), complexity S b → codimAtLeast S j →
            CardBound {h ∈ shiftPool (K:=K) n P B | geomGrid S ((Ideal.Quotient.mk Q) ∘ h)} (C*L^(n-j)) :=
  twoPrimeScaleShiftGrid (1/5) (4/5) (6/5) (by norm_num) (by norm_num) (by norm_num) K n b

end DimensionGrowth
