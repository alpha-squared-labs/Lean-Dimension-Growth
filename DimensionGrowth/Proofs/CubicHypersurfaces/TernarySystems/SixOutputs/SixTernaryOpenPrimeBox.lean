/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryOppositeRows
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScaleSinglePairBox
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Restore all vertex coordinates in the original masked quarter-scale
argument for six independent ternary quadrics. -/
public noncomputable section
open MvPolynomial Module NumberField Filter
open scoped Classical
namespace DimensionGrowth

theorem sixTernary_openPrimeBox_of_rows (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
    (p b : ℕ) (T : List (ℝ × ℕ)) (C S₀ : ℝ) (pos : 0<C) (quarter : ∀ a∈T,5*a.1-a.2≤23)
    (ordinary : ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
      (F : Poly k 9), p<ringChar k → F.IsHomogeneous 3 → geomNormal F 3 6 (fun _ ↦ True) →
      ∃ Z : Set (Vec (Alg k) 9), complexity Z 19 ∧ codimAtLeast Z 3 ∧
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      (∀ l, ‖singleFT ψ (centered F {x | ¬geomGrid Z x}) l‖≤S₀*residueSize k^6) ∧ rows (fun y : Vec k (9+9) ↦
        scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)) T b C)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : baseFreeNormalPrimeBox K n 3 6 (3/4) (5/4) := by
  by_cases enough : 9≤n
  swap
  · refine ⟨1,zero_lt_one,0,?_⟩
    intro B _ P Q _ big _
    let : Q.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field Q
    let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
    let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
    intro F _ _ char G geo model
    have bound := effective_le_variables G
    rw [(baseFreeNormal_residueQuotient char geo model).1] at bound
    exact (enough bound).elim
  obtain ⟨d,opposite⟩ := sixTernary_oppositeRows gauss
  obtain ⟨b₁,lift₁⟩ := scalarPiece_nonzeroQuotientRows 9 n b
  obtain ⟨b₂,lift₂⟩ := scalarPiece_nonzeroQuotientRows 9 n d
  let A := quotientFrequencyTable (n-9) T
  let D₀ := oppositeRankTable 9 (fun m ↦ 6-m)
  let D := quotientFrequencyTable (n-9) D₀
  have exps : ∀ a∈A++D,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4 := by
    intro a mem
    rcases List.mem_append.mp mem with first | last
    · exact quotientFrequency_quarterExponent enough _ (fun w hw ↦ (quarter w hw).trans_eq (by norm_num)) a first
    · exact quotientFrequency_quarterExponent enough _ (fun w hw ↦ (sixTernaryOpposite_quarter w hw).trans_eq (by norm_num)) a last
  let M₀ := max C S₀
  have mp : 0≤M₀ := pos.le.trans (le_max_left ..)
  obtain ⟨c,cp,B₀,box⟩ := quarterScale_box_of_singleAndPair budget difference K n 9 (n+19) (b₁+b₂)
    (by decide) (by decide) enough (M₀+2) (A++D) exps
  obtain ⟨B₁,charLarge⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)).eventually_gt_atTop ((p:ℝ)^finrank ℚ K))
  refine ⟨c,cp,max B₀ B₁,?_⟩
  intro B large P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let fieldSize := Fintype.ofFinite (𝓞 K ⧸ Q)
  let _ := fieldSize
  intro F hom nz char G geo model
  let k := 𝓞 K ⧸ Q
  have high : p<ringChar k := shiftPrime_largeCharacteristic K
    (charLarge B ((le_max_right ..).trans large)) big (Ideal.Quotient.mk Q) Ideal.mk_ker
  obtain ⟨rank,g,L,onto,eq,geom,pres⟩ := baseFreeNormal_residueQuotient char geo model
  have nonzero (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun h ↦ (hi.trans_lt char).not_ge
    (Nat.le_of_dvd lo ((ringChar.spec k i).mp h))
  let : NeZero (2:k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  obtain ⟨M,modelG,_⟩ := pres
  obtain ⟨Z,cz,z3,localRows⟩ := ordinary k g high geom.1 ⟨M,modelG,trivial⟩
  let U := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let bad := U ⁻¹' Z
  let S := {x : Vec k 9 | ¬geomGrid Z x}
  have mask : {y : Vec k n | ¬geomGrid bad y}=L ⁻¹' S := by
    ext x
    change (¬U (extendVec (algebraMap k (Alg k)) x)∈Z) ↔ ¬extendVec (algebraMap k (Alg k)) (L x)∈Z
    rw [geometricQuotient_extendVec]
  have z2 : codimAtLeast Z 2 := by
    rcases z3 with empty|⟨_,dim⟩
    · exact Or.inl empty
    · exact Or.inr ⟨by decide,dim.trans (by decide : (6:WithBot ℕ∞)≤7)⟩
  apply box B ((le_max_left ..).trans large) P Q small big apart F hom nz rank
    bad (complexity_linearPullback U cz) (codimAtLeast_surjectivePreimage U (geometricQuotient_surjective L onto) z2)
    g L S onto eq mask
  intro inst ψ nt
  have same : inst=fieldSize := Subsingleton.elim ..
  subst inst
  obtain ⟨single,pair⟩ := localRows ψ nt
  constructor
  · intro l
    exact (single l).trans (mul_le_mul_of_nonneg_right
      ((le_max_right C S₀).trans (le_add_of_nonneg_right (by norm_num))) (pow_nonneg (Nat.cast_nonneg _) _))
  let J (y : Vec k (n+n)) := if L (front y)=0 then 0 else
    scalarPiece ψ G {x | ¬geomGrid bad x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)
  let O (y : Vec k (n+n)) := if L (front y)=0 then 0 else
    scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front y) (back y)
  have jRows : rows J A b₁ M₀ := by
    dsimp only [J]
    rw [mask,eq]
    apply lift₁ k L onto ψ nt g S (fun _ _ a r ↦ a*r*(a+r)≠0) M₀ T mp
    obtain ⟨V,vs,loc⟩ := pair
    refine ⟨V,vs,?_⟩
    intro y
    obtain ⟨w,hw,mem,bd⟩ := loc y
    refine ⟨w,hw,mem,?_⟩
    dsimp only
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left C S₀) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    split_ifs
    · exact norm_zero.trans_le ((norm_nonneg _).trans bd)
    · exact bd
  have oRows : rows O D b₂ 2 := by
    dsimp only [O]
    rw [eq]
    simpa only [Set.preimage_univ] using lift₂ k L onto ψ nt g Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 D₀ (by norm_num)
      (opposite k g ψ geom.1 ⟨M,modelG,sixTernary_base_empty M⟩ nt ((by decide : 2<3).trans char).ne')
  refine ⟨fun y ↦ J y+O y,rows_add mp (by norm_num) jRows oRows,?_⟩
  intro h away l
  have nh : L h≠0 := by
    intro kernel
    apply away
    change polar G h=0
    rw [eq,polar_linearPullback,kernel,show polar g 0=0 by simp [polar],map_zero]
  simp only [J,O,show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),nh,ite_false]
  exact le_rfl

end DimensionGrowth
