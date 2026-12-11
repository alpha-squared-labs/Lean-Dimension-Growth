/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOppositeDeletion
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOppositeVertex
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.FixedTableKernelAverage
import DimensionGrowth.Proofs.ExponentialSums.Differencing.OrdinaryMaskedCorrelation
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockNonopposite
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.NumberTheory.LegendreSymbol.Complex
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The masked opposite-scalar correlation in an integral basis of the
original number field, using the unmasked Fourier rows and both deleted
endpoints in the same one-third-scale average. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- Any compact smooth box cutoff as in the two-prime difference supplies
the correlation weight at both endpoints. The same open is used at both endpoints for every displacement, including the vertex. -/
theorem planeBase_maskedOppositeAverage (gauss : Claim.quadraticAndScalarSums) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (one : 1≤A) :
    ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ t : ℝ, ∀ ht : 0<t, t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x, W x≠0 → ∀ i, integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(2/3:ℝ)) →
        ∀ (big : J∈primeDyad K (B^(4/3:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n),
          3<ringChar k → geoForm 3 F → singularCodim F 3 → (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
          let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
          let S := {x | (hessian F x).rank=8}
          ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _)⊆shiftPool (K:=K) n I B →
              (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x*
                (if appendMask S (red h) (red x)
                 then (oppositePhysicalKernel F (red h) (red x):ℂ) else 0)‖)/(B^(1/3:ℝ))^n
                ≤ C*B^((n:ℝ)-10/3) := by
  obtain ⟨d,original⟩ := planeBase_allOriginalOppositeRows gauss n
  let table := quotientFrequencyTable (n-8) planeBase_allOppositeTable
  have exps := planeBase_originalOppositeThird hn
  obtain ⟨v,vp,full⟩ := fixedTable_kernelAverage budget
    K n d table basis w 2 (by norm_num)
  obtain ⟨e,T,ep,deletion⟩ := planeBase_originalDeletedOppositeAverage K n A one
  refine ⟨v+e,max (max 2 ((2:ℝ)^finrank ℚ K*2+1)) T,add_nonneg vp ep,?_⟩
  intro B large t ht vol W finite outer I J sm big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char geo cod model red S D pool
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  have ws := shiftProduct_cutoffEndpoints basis u w hw t ht (A*B) finite outer
  obtain ⟨E⟩ := planeBase_originalEndpoint F char geo model
  have err := deletion B ((le_max_right ..).trans large) I J sm big apart F char geo cod model
    E D pool (shiftProduct basis w t ht) (fun h _ ↦ ws h)
  have two : 2≤B := (le_max_left ..).trans ((le_max_left ..).trans large)
  have room : (2:ℝ)^finrank ℚ K*2<B := by linarith [(le_max_right (2:ℝ) ((2:ℝ)^finrank ℚ K*2+1)).trans ((le_max_left ..).trans large)]
  let g (h x : Vec k n) := (oppositePhysicalKernel F h x:ℂ)
  let on (h x : Vec k n) := if appendMask S h x then g h x else 0
  let missing (h x : Vec k n) := if appendMask S h x then 0 else g h x
  let V (z : Vec k (n+n)) := scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)
  have ft : ∀ h∈D, ∀ l, ‖singleFT ψ (g (red h)) l‖≤‖V (Fin.append (red h) l)‖ := by
    intro h _ l
    have head : front (Fin.append (red h) l)=red h := funext (Fin.append_left (red h) l)
    have tail : back (Fin.append (red h) l)=l := funext (Fin.append_right (red h) l)
    simp only [V,head,tail,scalarPiece_opposite_physical ψ nt]
    exact le_of_eq (congrArg (fun f ↦ ‖singleFT ψ f l‖) (funext fun x ↦ by simp [g,appendMask]))
  have widths (h) (hit : h∈D) (i) := (pool hit).2.1 i
  have avg := full (1/3) (by norm_num) (by norm_num) exps B t ht two room vol I J
    (by norm_num;exact sm) (by norm_num;exact big) apart.symm ψ nt g D
    (fun h hit i ↦ ⟨(pool hit).1 i,(widths h hit i),fun v ↦ ((pool hit).2.2 i v).trans (by linarith)⟩)
    V (original k F ψ char geo cod model nt) ft
  let phys (f : Vec k n → Vec k n → ℂ) (h) := ∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x*f (red h) (red x)
  have summable (f : Vec k n → Vec k n → ℂ) (h) :
      Summable (fun x : Vec (𝓞 K) n ↦ shiftProduct basis w t ht h x*f (red h) (red x)) :=
    summable_of_hasFiniteSupport ((ws h).1.subset fun x hits ↦ left_ne_zero_of_mul hits)
  have bound (h) : ‖phys on h‖≤‖phys g h‖+‖phys missing h‖ := by
    have split : phys on h+phys missing h=phys g h := by
      dsimp only [phys]
      rw [←(summable on h).tsum_add (summable missing h)]
      apply tsum_congr
      intro x
      rw [←mul_add]
      by_cases keep : appendMask S (red h) (red x) <;> simp [on,missing,keep]
    have diff : phys on h=phys g h-phys missing h := eq_sub_of_add_eq split
    calc _ = ‖phys g h-phys missing h‖ := congrArg norm diff
         _ ≤ _ := norm_sub_le .. 
  have bp : 0<B := by linarith
  let den := (B^(1/3:ℝ))^n
  have pos : 0≤den := pow_nonneg (Real.rpow_nonneg bp.le _) _
  have reduce := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun h (_ : h∈D) ↦ bound h)) pos
  rw [Finset.sum_add_distrib,add_div] at reduce
  change (∑ h∈D,‖phys on h‖)/den≤_
  apply reduce.trans
  have regular : (∑ h∈D,‖phys g h‖)/den≤v*B^((n:ℝ)-10/3) := by
    simpa only [show ∀ x : ℝ,x-3-1/3=x-10/3 from fun _ ↦ by ring] using avg
  exact (add_le_add regular err).trans_eq (add_mul ..).symm

/-- A smooth cutoff of the integral box gives the masked opposite average
for the very same spatial function at the two endpoints. -/
theorem planeBase_cutoffOppositeAverage (gauss : Claim.quadraticAndScalarSums) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (fit : 8≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) :
    ∃ (u : ℝ→ℝ) (A C B₀ : ℝ), HasCompactSupport u ∧ 1≤A ∧ 0≤C ∧
      (∀ z,0≤u z ∧ u z≤1) ∧ ∀ B ≥ B₀,
      let t := B^((finrank ℚ K:ℝ)⁻¹)
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite ∧ (∀ x,(∀ i,integralWidth (x i:K) B) → W x=1) ∧
      (∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (A*B)) ∧
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(2/3:ℝ)) →
        ∀ (big : J∈primeDyad K (B^(4/3:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → geoForm 3 F → singularCodim F 3 →
          (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
          let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
          ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _)⊆shiftPool (K:=K) n I B →
            (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, ((W (x+h)*W x:ℝ):ℂ)*
              (if appendMask {z | (hessian F z).rank=8} (red h) (red x)
                then (oppositePhysicalKernel F (red h) (red x):ℂ) else 0)‖)/(B^(1/3:ℝ))^n
              ≤ C*B^((n:ℝ)-10/3) := by
  obtain ⟨u,w,A,compact,one,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨C,T,cp,main⟩ := planeBase_maskedOppositeAverage gauss budget K n fit basis u w hw A one
  refine ⟨u,A,C,max 1 T,compact,one,cp,fun z ↦ (hw z).2,?_⟩
  intro B large t W
  have bp : 0<B := zero_lt_one.trans_le ((le_max_left ..).trans large)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^(finrank ℚ K)=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [vol] at inner outer
  refine ⟨finite,inner,outer,?_⟩
  intro I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char geo cod model red D pool
  have est := main B ((le_max_right ..).trans large) t ht vol finite outer I J small big apart F char geo cod model D pool
  simpa only [W,red,shiftProduct_as_cutoffPair basis u w (fun z ↦ (hw z).1)] using est

end DimensionGrowth
