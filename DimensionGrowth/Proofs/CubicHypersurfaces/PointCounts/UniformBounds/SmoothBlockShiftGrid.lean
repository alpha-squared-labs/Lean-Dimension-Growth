/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockHessianGeometry
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeHigh
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeAveraging
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata

/-! Pullback of the actual geometric cubic Hessian rank loci to short
displacements of the small prime. The two dyadic windows may use any
nonnegative exponent and the original difference box a fixed dilation. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem shiftGrid_primeScales (K : Type) [Field K] [NumberField K] (n b : ℕ) (A : ℝ) (hA : 1≤A) :
    ∃ C ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ θ ≥ (0:ℝ),
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(1-θ))) (big : Q∈primeDyad K (B^(1+θ))),
        Q≠P →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        ∀ (S : Set (Vec (Alg (𝓞 K ⧸ Q)) n)) (j : ℕ), complexity S b → codimAtLeast S j →
          CardBound {h∈shiftPool (K:=K) n P (A*B) | geomGrid S ((Ideal.Quotient.mk Q) ∘ h)} (C*L^(n-j)) := by
  obtain ⟨c,grid⟩ := constructibleGrid_bound b n
  let a := max 1 c
  let d := finrank ℚ K
  let v := (3:ℝ)^d*A
  have va : 1≤v := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA
  have ao : 1≤a := le_max_left ..
  refine ⟨a*v^n,one_le_mul_of_one_le_of_one_le ao (one_le_pow₀ va),max 2 ((2:ℝ)^d*A+1),?_⟩
  intro B high θ hp L P Q small big distinct
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let k := 𝓞 K ⧸ Q
  let ι := algebraMap k (Alg k)
  let ρ := ι.comp (Ideal.Quotient.mk Q)
  obtain ⟨two,apart⟩ := max_le_iff.mp high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := Real.one_le_rpow bo hp
  have wo := one_le_mul_of_one_le_of_one_le hA bo
  have normpos : 0<(P.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le small.2.2.1
  have width : A*B/P.absNorm≤A*L := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
    apply (div_le_iff₀ normpos).mpr
    calc B=L*B^(1-θ) := by dsimp only [L];rw [←Real.rpow_add bp,show θ+(1-θ)=1 by ring,Real.rpow_one]
         _ ≤ _ := mul_le_mul_of_nonneg_left small.2.2.1 (zero_le_one.trans lo)
  have room : (2:ℝ)^d*(A*B)<(P.absNorm:ℝ)*Q.absNorm := calc
    _ = ((2:ℝ)^d*A)*B := (mul_assoc ..).symm
    _ < B*B := mul_lt_mul_of_pos_right (by linarith) bp
    _ = B^(1-θ)*B^(1+θ) := by rw [←Real.rpow_add bp,show 1-θ+(1+θ)=2 by ring,Real.rpow_two,sq]
    _ ≤ _ := mul_le_mul small.2.2.1 big.2.2.1 (Real.rpow_nonneg bp.le _) normpos.le
  intro S j complex dim
  have side : CardBound {x : 𝓞 K | x∈P ∧ integralWidth (x:K) (A*B)} (v*L) := by
    simpa [v,d,mul_assoc] using (idealCosetWidth_card P small.1 0 (A*B) (zero_le_one.trans wo)).weaken
      (mul_le_mul_of_nonneg_left (max_le (one_le_mul_of_one_le_of_one_le hA lo) width) (by positivity))
  let T := side.1.toFinset
  let G : Fin n → Finset (Alg k) := fun _ ↦ T.image ρ
  let m := max 1 T.card
  have size : (m:ℝ)≤v*L := by
    dsimp only [m]
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le va lo) (by simpa only [T,←Set.ncard_eq_toFinset_card] using side.2)
  have dimension : dimAtMost S (n-j:ℕ) := by
    rcases dim with empty|⟨_,le⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le S le
  have cls := grid (Alg k) S G (n-j) m (le_max_left ..) complex dimension
    (fun _ ↦ Finset.card_image_le.trans (le_max_right ..))
  let z (h : Vec (𝓞 K) n) : Vec (Alg k) n := ρ ∘ h
  let X := {h∈shiftPool (K:=K) n P (A*B) | geomGrid S ((Ideal.Quotient.mk Q) ∘ h)}
  have maps : Set.MapsTo z X (S ∩ gridSet G) := fun h hh ↦ ⟨hh.2,fun i ↦
    Finset.mem_image_of_mem ρ (side.1.mem_toFinset.mpr ⟨hh.1.1 i,hh.1.2.1 i,hh.1.2.2 i⟩)⟩
  have inj : Set.InjOn z X := by
    intro x hx y hy eq
    funext i
    apply reduction_injective_on_coset P Q 0 (zero_le_one.trans wo) (Ideal.isCoprime_of_isMaximal distinct.symm) room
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

/-- An original set of short shifts of residue-field rank at most r has
size O(L^(n-(m-r))). The only geometric input is the preserved smooth block. -/
theorem smoothBlock_rankShiftCount (K : Type) [Field K] [NumberField K] (m s r : ℕ) (hm : 1≤m) (A : ℝ) (hA : 1≤A) :
    ∃ C ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ θ ≥ (0:ℝ),
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(1-θ))) (big : Q∈primeDyad K (B^(1+θ))), Q≠P →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ (F : Poly (𝓞 K ⧸ Q) (m+s)), F.IsHomogeneous 3 →
      singularCone (geometric (freezeTrailing (0:Vec (𝓞 K ⧸ Q) s) F))⊆{0} →
      (2:Alg (𝓞 K ⧸ Q))≠0 → (3:Alg (𝓞 K ⧸ Q))≠0 → ∀ D : Finset (Vec (𝓞 K) (m+s)),
      (D:Set _)⊆shiftPool (K:=K) (m+s) P (A*B) →
      (∀ h∈D,(hessian F ((Ideal.Quotient.mk Q) ∘ h)).rank≤r) →
      (D.card:ℝ)≤C*L^(m+s-(m-r)) := by
  obtain ⟨b,complex⟩ := hessianRankLt_complexity (m+s) (r+1)
  obtain ⟨c,co,B₀,grid⟩ := shiftGrid_primeScales K (m+s) b A hA
  refine ⟨c,co,B₀,?_⟩
  intro B high θ nonneg L P Q small big distinct
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro F hom smooth h2 h3 D inside ranks
  let k := 𝓞 K ⧸ Q
  let S := {v | (hessian (geometric F) v).rank≤r}
  have bounded : complexity S b := by
    simpa only [S,Nat.lt_succ_iff] using complex (Alg k) (geometric F) (hom.map _)
  have result := grid B high θ nonneg P Q small big distinct S (m-r) bounded (smoothBlock_hessianCodim hm F hom smooth h2 h3 r)
  have bound := result.subset (S:=(D:Set _)) (fun h mem ↦ by
    refine ⟨inside mem,?_⟩
    change (hessian (geometric F) (extendVec (algebraMap k (Alg k)) ((Ideal.Quotient.mk Q) ∘ h))).rank≤r
    rw [geometricHessian_rank]
    exact ranks h mem)
  simpa only [Set.ncard_coe_finset] using bound.2

end DimensionGrowth
