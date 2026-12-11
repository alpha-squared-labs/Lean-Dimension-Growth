/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FixedShiftPolarPoisson
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeAnnuli
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Single Fourier support on a quotient, and its Poisson completion on the
original lattice at the quarter scale of the eight- and nine-variable models. -/

public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- The mask pulls back along the residue quotient. Its single transform
is supported on the annihilator of the entire kernel, including at zero. -/
theorem quotient_singleSupport {k : Type} [Field k] [Fintype k] {n s : ℕ} (lo : 3≤s)
    (G : Poly k s) (L : Vec k n →ₗ[k] Vec k s) (onto : Function.Surjective L)
    (O : Set (Vec k s)) (ψ : AddChar k ℂ) (nt : ψ≠1) (C : ℝ) (cp : 0≤C)
    (bound : ∀ l, ‖singleFT ψ (centered G O) l‖≤C*residueSize k^(s-3)) :
    ∃ S : Set (Vec (Alg k) n), complexity S (n+(n+1)+1) ∧ codimAtLeast S (n-s) ∧
      ∀ l, let T := singleFT ψ (centered (linearPullback L G) (L ⁻¹' O)) l
        (¬geomGrid S l → T=0) ∧ ‖T‖≤C*residueSize k^(n-3) := by
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : L (R y)=y := DFunLike.congr_fun right y
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have ker : finrank k L.ker=n-s := by omega
  let S := baseSpace (coordinateAnnihilator L.ker)
  have dim : finrank k (coordinateAnnihilator L.ker)=s := by
    have h := coordinateAnnihilator_rank L.ker
    omega
  refine ⟨S,quadricZeroCentre_linearSpace_complexity S,Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [subspace_affineDim,baseSpace_finrank,dim,Nat.sub_sub_self (by omega : s≤n)]
  have pull : centered (linearPullback L G) (L ⁻¹' O)=centered G O ∘ L := by
    funext x
    simp only [centered,Set.mem_preimage,eval_linearPullback,Function.comp_apply]
  intro l T
  have lift := singleFT_surjectivePullback ψ nt L R split (centered G O) l
  have eq := quotientFourierFrequency_iff L R split l
  dsimp only [T]
  rw [pull]
  by_cases on : ∀ v∈L.ker,dot l v=0
  · rw [lift.1 (eq.mpr on),norm_mul,norm_pow,Complex.norm_natCast,ker]
    have mem := (mem_coordinateAnnihilator L.ker l).mpr on
    have loc : geomGrid (S : Set (Vec (Alg k) n)) l := Submodule.subset_span ⟨l,mem,rfl⟩
    refine ⟨fun off ↦ (off loc).elim,?_⟩
    calc
      _ ≤ residueSize k^(n-s)*(C*residueSize k^(s-3)) :=
        mul_le_mul_of_nonneg_left (bound _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := by rw [show n-3=n-s+(s-3) by omega,pow_add];ring
  · rw [lift.2 (fun h ↦ on (eq.mp h)),norm_zero]
    exact ⟨fun _ ↦ rfl,mul_nonneg cp (pow_nonneg (Nat.cast_nonneg _) _)⟩

/-- The codimension of the annihilator is counted in the original
frequency space. A fixed zero displacement adds the other n equations. -/
theorem quarterScale_singlePoisson (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n s : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (M : ℝ) (mo : 1≤M) :
    ∃ U ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : Q∈primeDyad K (B^(5/4:ℝ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
      ∀ (g : Vec (𝓞 K ⧸ Q) n → ℂ) (S : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
      complexity S (n+(n+1)+1) → codimAtLeast S (n-s) →
      (∀ l, (¬geomGrid S l → singleFT ψ g l=0) ∧ ‖singleFT ψ g l‖≤M*residueSize (𝓞 K ⧸ Q)^(n-3)) →
      ‖∑' x,shiftProduct b w t ht 0 x*g ((Ideal.Quotient.mk Q) ∘ x)‖ ≤
        U*(Q.absNorm:ℝ)^(n-3)/(B^(1/4:ℝ))^(n-s) := by
  obtain ⟨d,geom⟩ := fixedShiftFrequency_supports n (n+(n+1)+1)
  obtain ⟨U,up,complete⟩ := budget K n d b w M (n-3:ℕ) mo
  let T := (2:ℝ)^finrank ℚ K*M
  refine ⟨U,up,max 2 (T+1),?_⟩
  intro B high t ht vol P Q small big dis
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nt g S cx cod localBound
  have two : 2≤B := (le_max_left ..).trans high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨cop,scale,_,low,upper,apart⟩ := twoPrime_dyadic_scales (M:=M) (θ:=1/4) bp
    (by norm_num;exact small) (by norm_num;exact big) dis ((lt_add_one T).trans_le ((le_max_right ..).trans high))
  let k := 𝓞 K ⧸ Q
  let L := B^(1/4:ℝ)
  let H : Finset (Vec (𝓞 K) n) := {0}
  let Z := (Fin.append (0 : Vec (Alg k) n)) '' S
  obtain ⟨cz,dz⟩ := geom (Alg k) 0 S (n-s) cx cod
  let F (z : Vec k (n+n)) := if front z=0 then singleFT ψ g (back z) else 0
  have card : residueSize (𝓞 K ⧸ Q)=(Q.absNorm:ℝ) := by
    change (Fintype.card (𝓞 K ⧸ Q):ℝ)=(Q.absNorm:ℝ)
    rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have loc (z : Vec k (n+n)) (off : ¬geomGrid Z z) : F z=0 := by
    dsimp only [F]
    split
    swap
    · rfl
    rename_i first
    apply (localBound _).1
    intro mem
    apply off
    refine ⟨_,mem,?_⟩
    have axis : extendVec (algebraMap k (Alg k)) (front (n:=n) z)=0 := by rw [first];ext;simp [extendVec]
    rw [←axis]
    funext i
    cases i using Fin.addCases <;> simp [front,back,extendVec,k,-Fin.natAdd_eq_addNat]
  have amplitude (z : Vec k (n+n)) : ‖F z‖≤M*(Q.absNorm:ℝ)^((n-3:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    dsimp only [F]
    split
    · simpa only [card] using (localBound (back z)).2
    · rw [norm_zero]; exact mul_nonneg (zero_le_one.trans mo) (pow_nonneg (Nat.cast_nonneg _) _)
  have width (h) (mem : h∈H) (i : Fin n) : h i∈P ∧ integralWidth (h i:K) (M*B) := by
    obtain rfl := Finset.mem_singleton.mp mem
    exact ⟨P.zero_mem, isIntegral_zero, fun v ↦ by simp [finrank_pos.ne',mul_nonneg (zero_le_one.trans mo) bp.le]⟩
  let ρ (z : H × Vec (dualIdeal Q) n) := poissonResidue Q big.1 ψ (AddChar.IsPrimitive.of_ne_one nt) z.1.val z.2
  have first (z : H × Vec (dualIdeal Q) n) : front (ρ z)=0 := by
    have zero := Finset.mem_singleton.mp z.1.property
    funext i
    simp [ρ,poissonResidue,front,zero]
  have normed := (complete B (1/4) t ht two (by norm_num) (by norm_num) vol P Q big.1 small.1 cop
    scale low upper apart ψ nt H width Z (n+(n-s)) F cz dz loc amplitude).2.1
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have physical := (shiftKernelAverage_le_poissonMass b w Q big.1 ψ nt (fun _ ↦ g) H L t lp ht).2
  have bound : ‖∑' x,shiftProduct b w t ht 0 x*g ((Ideal.Quotient.mk Q) ∘ x)‖/L^n ≤
      U*(Q.absNorm:ℝ)^((n-3:ℕ):ℝ)*L^(-((n+(n-s):ℕ):ℤ)) := by
    apply le_trans _ normed
    simpa only [F,show ∀ z : H × Vec (dualIdeal Q) n, front (ρ z)=0 from first,ite_true,
      H,Finset.sum_singleton,shiftProduct,Function.comp_def,ρ] using physical
  rw [Real.rpow_natCast,Nat.cast_add,neg_add_rev,zpow_add₀ lp.ne',zpow_neg L ((n-s:ℕ):ℤ),
    zpow_neg L (n:ℤ),zpow_natCast,zpow_natCast] at bound
  apply (div_le_div_iff_of_pos_right (pow_pos lp n)).mp
  change _ / L^n ≤ (U*(Q.absNorm:ℝ)^(n-3)/L^(n-s))/L^n
  simpa only [div_eq_mul_inv,mul_assoc] using bound

end DimensionGrowth
