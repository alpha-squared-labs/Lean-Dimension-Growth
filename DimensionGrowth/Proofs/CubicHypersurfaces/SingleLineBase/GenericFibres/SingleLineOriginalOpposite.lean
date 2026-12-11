/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineDyadicPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows

/-! Original opposite-scalar rows and the physical cost of lifting the
two masks, on the same small- and large-prime displacement pool. -/
public noncomputable section
open Module NumberField MvPolynomial Filter
open scoped Classical Topology
namespace DimensionGrowth

/-- The fixed effective table already satisfies the fifth-scale test. -/
private theorem effectiveOppositeBudget (f : ℕ) (hf : 4≤f) :
    ∀ a∈oppositeRankTable (f+4) singleLineOppositeCost,6*a.1-a.2≤5*((f+4:ℕ):ℝ)-16 := by
  intro a mem
  rcases oppositeRankTable_mem mem with rfl | ⟨m,full,pos,le,par,rfl⟩
  · simp only [Nat.cast_zero,mul_zero,sub_zero]
    have enough : (8:ℝ)≤((f+4:ℕ):ℝ) := by exact_mod_cast (show 8≤f+4 by omega)
    linarith
  · simpa only [oppositeRow,costRow,displacementCost,singleLineOppositeCost,ite_eq_right pos.ne'] using oppositeRow_budget le full par

/-- Every presented effective quotient has the same fixed table on the
actual original displacements and frequencies. The cut is Lh ≠ 0. -/
theorem singleLine_quotientOppositeRows (n f : ℕ) (hf : 4≤f) (room : f+4≤n) :
    let s := f+4
    let table := quotientFrequencyTable (n-s) (oppositeRankTable s singleLineOppositeCost)
    ∃ b : ℕ, table.length≤b ∧ (∀ a∈table,6*a.1-a.2≤5*(n:ℝ)-16) ∧
      ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ), 3<ringChar k → ψ≠1 →
      ∀ (G : Poly k s) (F : Poly k n) (L : Vec k n →ₗ[k] Vec k s),
        Function.Surjective L → F=linearPullback L G → G.IsHomogeneous 3 →
        geomNormal G 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
        rows (fun z : Vec k (n+n) ↦ if L (front z)=0 then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) table b 2 := by
  intro s table
  obtain ⟨b,_,effectiveRows⟩ := singleLine_oppositeFixedRows f hf
  obtain ⟨d,lift⟩ := scalarPiece_nonzeroQuotientRows s n b
  refine ⟨max d table.length,le_max_right ..,?_,?_⟩
  · intro a mem
    have test := quotientFrequency_fifthExponent room _ (effectiveOppositeBudget f hf) a mem
    linarith
  intro k _ _ ψ char nt G F L onto eq hom model
  have nz (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  have base := effectiveRows k G ψ hom model nt (by omega)
  obtain ⟨S,sets,bounds⟩ := lift k L onto ψ nt G Set.univ
    (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) base
  rw [eq]
  refine ⟨S,fun a mem ↦ ⟨(sets a mem).1.enlarge (le_max_left ..),(sets a mem).2⟩,?_⟩
  simpa only [Set.preimage_univ] using bounds

/-- On the original cubic, the omitted shifts are precisely the true
vertex. All other shifts meet the fifth-scale budget. -/
theorem singleLine_originalOppositeFits (n f : ℕ) (hf : 4≤f) (room : f+4≤n) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3<ringChar k → geoForm 3 F → ψ≠1 →
      geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
      fitsFifth (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b := by
  obtain ⟨b,len,budget,rows⟩ := singleLine_quotientOppositeRows n f hf room
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo nt shape
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  obtain ⟨eff,G,L,onto,eq,geoG,model⟩ := normalForms_residueQuotient _
    (fun M _ h present hom ↦ M.genericallyFinite_effective present h.2.1 hom) char geo shape
  have ker := surjectiveQuotient_vertex_of_effective L onto G eq eff
  refine ⟨_,len,budget,?_⟩
  simp only [ker,SetLike.mem_coe,LinearMap.mem_ker]
  exact rows k ψ char nt G F L onto eq geoG.1 model

/-- Summed over any subset of the actual shift pool and divided by
Lⁿ, the original endpoint error costs O(B^(n−16/5)). This applies
to the very mask used in the single transform and diagonal. -/
theorem singleLine_deletedOppositeAverage (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (hn : 2≤n) (D : ℝ) (hd : 1≤D) :
    ∃ C B₀ : ℝ, 0≤C ∧ ∀ B≥B₀, ∀ (P J : Ideal (𝓞 K)), P∈primeDyad K (B^(4/5:ℝ)) →
      ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (F : Poly k n) (U : Set (Vec (Alg k) n)), complexity Uᶜ b → codimAtLeast Uᶜ 2 →
      ∀ (H : Finset (Vec (𝓞 K) n)), (H:Set _)⊆shiftPool (K:=K) n P B →
      ∀ (W : Vec (𝓞 K) n → Vec (𝓞 K) n → ℂ), (∀ h∈H, (Function.support (W h)).Finite ∧
        (∀ x, ‖W h x‖≤1) ∧ ∀ x,W h x≠0 → ∀ i,integralWidth (x i:K) (D*B) ∧ integralWidth ((x+h) i:K) (D*B)) →
      let O := {x | geomGrid U x}
      let red (x : Vec (𝓞 K) n) := Ideal.Quotient.mk J ∘ x
      (∑ h∈H, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask O (red h) (red x) then 0 else
        (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/5:ℝ))^n ≤ C*B^((n:ℝ)-16/5) := by
  obtain ⟨a,ha,B₁,grid⟩ := fifthScaleShiftGrid K n 0
  obtain ⟨c,cp,each⟩ := codimTwo_oppositeDeletion K n b D hd
  obtain ⟨B₂,large⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop ((2:ℝ)^finrank ℚ K*D))
  refine ⟨a*c,max 2 (max B₁ B₂),mul_nonneg (zero_le_one.trans ha) cp.le,?_⟩
  intro B high P J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F U cx cod H sub W weights O red
  obtain ⟨two,late⟩ := max_le_iff.mp high
  obtain ⟨t₁,t₂⟩ := max_le_iff.mp late
  have bp : 0<B := by linarith
  have hp : 0<(B^(1/5:ℝ))^n := pow_pos (Real.rpow_pos_of_pos bp _) _
  have qp : 0<(J.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have diameter : (2:ℝ)^finrank ℚ K*(D*B)<J.absNorm := calc
    _ = ((2:ℝ)^finrank ℚ K*D)*B := (mul_assoc ..).symm
    _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right (large B t₂) bp
    _ = B^(6/5:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
    _ ≤ _ := big.2.2.1
  have openEq : {y | ¬geomGrid Uᶜ y}=O := by ext; simp [O,geomGrid]
  let err (h : Vec (𝓞 K) n) := ‖∑' x : Vec (𝓞 K) n,W h x*(if appendMask O (red h) (red x) then 0 else
        (oppositePhysicalKernel F (red h) (red x):ℂ))‖
  have one (h) (hh : h∈H) : err h≤c*B^((n:ℝ)-16/5) := by
    obtain ⟨finite,unit,wth⟩ := weights h hh
    have e := each B (by linarith) J diameter F Uᶜ cx cod h (W h) finite unit wth
    rw [openEq] at e
    apply e.trans
    calc
      _ ≤ c*B^(n-2)/B^(6/5:ℝ) := div_le_div_of_nonneg_left (mul_nonneg cp.le (pow_nonneg bp.le _))
        (Real.rpow_pos_of_pos bp _) big.2.2.1
      _ = _ := by
        rw [mul_div_assoc,←Real.rpow_natCast,←Real.rpow_sub bp,Nat.cast_sub hn,Nat.cast_ofNat]
        congr 2
        ring
  have cnt : (H.card:ℝ)≤a*(B^(1/5:ℝ))^n := by
    simpa only [Set.ncard_coe_finset] using ((grid B t₁ P J small big apart.symm).1.subset sub).2
  apply (div_le_iff₀ hp).mpr
  calc _ ≤ ∑ _h∈H,c*B^((n:ℝ)-16/5) := Finset.sum_le_sum one
       _ = (H.card:ℝ)*(c*B^((n:ℝ)-16/5)) := by rw [Finset.sum_const,nsmul_eq_mul]
       _ ≤ (a*(B^(1/5:ℝ))^n)*(c*B^((n:ℝ)-16/5)) := mul_le_mul_of_nonneg_right cnt
         (mul_nonneg cp.le (Real.rpow_nonneg bp.le _))
       _ = _ := by ring

end DimensionGrowth
