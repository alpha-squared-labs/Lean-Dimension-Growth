/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletionAverage
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.FixedTableKernelAverage
import DimensionGrowth.Proofs.ExponentialSums.Differencing.OrdinaryMaskedCorrelation
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockNonopposite
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletedGrid
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
import Mathlib.NumberTheory.LegendreSymbol.Complex
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The two-prime opposite-scalar average shared by the four- and
five-output plane-conic systems. A displacement set of codimension
four pays for both deleted endpoints at the quarter scale. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth.ConicOppositeAverage


abbrev LowSupport (n : ℕ) (P : (k : Type) → [Field k] → Poly k n → Prop) :=
  ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),3<ringChar k → geoForm 3 F → P k F →
    let S := {h | (hessian (geometric F) h).rank≤2}
    complexity S b ∧ codimAtLeast S 4

abbrev OriginalRows (n : ℕ) (P : (k : Type) → [Field k] → Poly k n → Prop) (T : List (ℝ × ℕ)) :=
  ∃ b : ℕ, (∀ a∈T,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4) ∧
    ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3<ringChar k → geoForm 3 F → P k F → ψ≠1 →
      rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) T b 2

/-- The actual small-prime shifts of geometric Hessian rank at most two
save four factors of the short scale, uniformly in the reduced cubic. -/
theorem lowShiftCount (K : Type) [Field K] [NumberField K] (n : ℕ) (P : (k : Type) → [Field k] → Poly k n → Prop) (support : LowSupport n P) :
    ∃ a ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/4:ℝ)
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(3/4:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(5/4:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → geoForm 3 F → P k F →
          ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
            let red := fun h : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ h
            let low := fun h ↦ (hessian (geometric F) (extendVec (algebraMap k (Alg k)) (red h))).rank ≤ 2
            (D.card:ℝ) ≤ a*L^n ∧ ((D.filter low).card:ℝ) ≤ a*L^(n-4) := by
  obtain ⟨c,support⟩ := support
  obtain ⟨a,one,B₀,count⟩ := twoPrimeScaleShiftGrid (1/4) (3/4) (5/4) (by norm_num) (by norm_num) (by norm_num) K n c
  refine ⟨a,one,B₀,?_⟩
  intro B large L I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char geo model D sub red low
  let T := {h | (hessian (geometric F) h).rank≤2}
  obtain ⟨complex,codim⟩ := support k F char geo model
  obtain ⟨allShifts,strata⟩ := count B large I J small big apart
  have few := strata T 4 complex codim
  have filtered : ((D.filter low : Finset _) : Set _) ⊆
      {h ∈ shiftPool (K:=K) n I B | geomGrid T (red h)} :=
    fun _ mem ↦ ⟨sub (Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2⟩
  simpa only [Set.ncard_coe_finset] using And.intro (allShifts.subset sub).2 (few.subset filtered).2

/-- Averaging the two deleted endpoints over the actual shifts at the selected
ideals. Both the members and their hyperplane masks may vary with the prime. -/
theorem deletedOppositeAverage (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 4≤n)
    (A : ℝ) (one : 1≤A) (P : (k : Type) → [Field k] → Poly k n → Prop) (support : LowSupport n P) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(3/4:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(5/4:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → geoForm 3 F → P k F →
        ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)), admissibleOpen H O b →
        ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
        ∀ (W : Vec (𝓞 K) n → Vec (𝓞 K) n → ℂ),
          (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
            ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
          let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ x
          let S := {x | geomGrid O x}
          (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask S (red h) (red x)
            then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/4:ℝ))^n ≤
              C*B^((n:ℝ)-13/4) := by
  obtain ⟨a,ha,B₁,shifts⟩ := lowShiftCount K n P support
  obtain ⟨C,B₂,cp,average⟩ := oppositeDeleted_averageAt (1/4) (5/4) 4 (by norm_num) (by norm_num) K n b hn (by omega) A a one (zero_le_one.trans ha)
  refine ⟨C,max B₁ B₂,cp,?_⟩
  intro B large I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char geo model H O adm D sub W wt
  obtain ⟨allShifts,few⟩ := shifts B ((le_max_left ..).trans large) I J small big apart F char geo model D sub
  simpa only [show ∀ x : ℝ,x-2-5/4=x-13/4 from fun _ ↦ by ring] using
    average B ((le_max_right ..).trans large) J big F geo.1 H O adm D W wt allShifts few

/-- Any compact smooth box cutoff as in the two-prime difference supplies
the correlation weight at both endpoints. The same open is used at both endpoints for every displacement, outside the vertex. -/
theorem maskedOppositeAverage (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 4≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (one : 1≤A) (P : (k : Type) → [Field k] → Poly k n → Prop) (support : LowSupport n P)
    (table : List (ℝ × ℕ)) (tableRows : OriginalRows n P table) :
    ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ t : ℝ, ∀ ht : 0<t, t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x, W x≠0 → ∀ i, integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(3/4:ℝ)) →
        ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n),
          3<ringChar k → geoForm 3 F → P k F →
          ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)), admissibleOpen H O b →
            let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
            let S := {x | geomGrid O x}
            ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _)⊆shiftPool (K:=K) n I B →
              (∀ h∈D,red h∉vertex F) →
              (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x*
                (if appendMask S (red h) (red x)
                 then (oppositePhysicalKernel F (red h) (red x):ℂ) else 0)‖)/(B^(1/4:ℝ))^n
                ≤ C*B^((n:ℝ)-13/4) := by
  obtain ⟨d,exps,original⟩ := tableRows
  obtain ⟨v,vp,full⟩ := fixedTable_kernelAverage (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved)
    K n d table basis w 2 (by norm_num)
  obtain ⟨e,T,ep,deletion⟩ := deletedOppositeAverage K n b (by omega) A one P support
  refine ⟨v+e,max (max 2 ((2:ℝ)^finrank ℚ K*2+1)) T,add_nonneg vp ep,?_⟩
  intro B large t ht vol W finite outer I J sm big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char geo model H O adm red S D pool away
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  have ws := shiftProduct_cutoffEndpoints basis u w hw t ht (A*B) finite outer
  have err := deletion B ((le_max_right ..).trans large) I J sm big apart F char geo model
    H O adm D pool (shiftProduct basis w t ht) (fun h _ ↦ ws h)
  have two : 2≤B := (le_max_left ..).trans ((le_max_left ..).trans large)
  have room : (2:ℝ)^finrank ℚ K*2<B := by linarith [(le_max_right (2:ℝ) ((2:ℝ)^finrank ℚ K*2+1)).trans ((le_max_left ..).trans large)]
  let g (h x : Vec k n) := (oppositePhysicalKernel F h x:ℂ)
  let on (h x : Vec k n) := if appendMask S h x then g h x else 0
  let missing (h x : Vec k n) := if appendMask S h x then 0 else g h x
  let V (z : Vec k (n+n)) := if front z∈vertex F then 0 else scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)
  have ft : ∀ h∈D, ∀ l, ‖singleFT ψ (g (red h)) l‖≤‖V (Fin.append (red h) l)‖ := by
    intro h mem l
    have head : front (Fin.append (red h) l)=red h := funext (Fin.append_left (red h) l)
    have tail : back (Fin.append (red h) l)=l := funext (Fin.append_right (red h) l)
    simp only [V,head,tail,away h mem,ite_false,scalarPiece_opposite_physical ψ nt]
    exact le_of_eq (congrArg (fun f ↦ ‖singleFT ψ f l‖) (funext fun x ↦ by simp [g,appendMask]))
  have widths (h) (hit : h∈D) (i) := (pool hit).2.1 i
  have avg := full (1/4) (by norm_num) (by norm_num) exps B t ht two room vol I J
    (by norm_num;exact sm) (by norm_num;exact big) apart.symm ψ nt g D
    (fun h hit i ↦ ⟨(pool hit).1 i,(widths h hit i),fun v ↦ ((pool hit).2.2 i v).trans (by linarith)⟩)
    V (original k F ψ char geo model nt) ft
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
  let den := (B^(1/4:ℝ))^n
  have pos : 0≤den := pow_nonneg (Real.rpow_nonneg bp.le _) _
  have reduce := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun h (_ : h∈D) ↦ bound h)) pos
  rw [Finset.sum_add_distrib,add_div] at reduce
  change (∑ h∈D,‖phys on h‖)/den≤_
  apply reduce.trans
  have regular : (∑ h∈D,‖phys g h‖)/den≤v*B^((n:ℝ)-13/4) := by
    simpa only [show ∀ x : ℝ,x-3-1/4=x-13/4 from fun _ ↦ by ring] using avg
  exact (add_le_add regular err).trans_eq (add_mul ..).symm

end DimensionGrowth.ConicOppositeAverage
