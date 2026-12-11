/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryRegularPair
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryRegularComplexity
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryRegularBlockRanks
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencySupports
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo

/-! In odd width, `Claim.regularTernaryCentre` kills the top normal degree on the original
regular-centre mask. This suffices for the entire regular-centre
fifth-scale estimate at width nine, with no exceptional frequency. -/

public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

/-- After fixing the original scalars, odd width saves a half power
uniformly in all original displacements and frequencies. -/
theorem largeTernary_oddFixedPairBound (m : ℕ) (par : Odd m)
    (regular : Claim.regularTernaryCentre referenceEtale := RegularTernaryCentre.referenceEtale_regularTernaryCentre) :
    ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (F : Poly k (m+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k m), M.IsSymm → M.det≠0 → ∀ (B : Fin m → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (c : Poly k 3), c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      ∀ (h w : Vec k (m+3)) (a b : k), a+b≠0 →
      let y := fun z : Vec k (m+3) ↦ back (m:=m) z 0
      ‖phaseSum ψ {x | appendMask {z | y z≠0} h x ∧ y (x+(b/(a+b)) • h)≠0}
        (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)‖ ≤ C*residueSize k^(((m:ℝ)+5)/2) := by
  obtain ⟨C,p,trace⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti (max 7 m)
  obtain ⟨d,ranks⟩ := RegularTernaryCentre.blockRanks m regular
  refine ⟨C,max (max 2 p) d,?_⟩
  intro k _ _ _ _ prime ψ nt F hom M sym det B bh c ch model h w a b den y
  let ι := algebraMap k (Alg k)
  let σ := a+b
  let r := b/σ
  let u := σ*r*(1-r)
  let f := w+u • gradientAt F h
  let A := (4:k)⁻¹ • M⁻¹
  let v := front (n:=3) f
  let l := back (m:=m) f
  let Z := RegularTernaryCentre.phase (A.map ι) (fun i ↦ geometric (B i)) (geometric c)
    (extendVec ι v) (ι σ) (ι (r*y h)) (ι ((r-1)*y h))
  have base : max 2 p < ringChar k := (le_max_left ..).trans_lt prime
  have odd : ringChar k≠2 := ne_of_gt ((le_max_left ..).trans_lt base)
  have ns : ι σ≠0 := (map_ne_zero ι).mpr den
  have size := RegularTernaryCentre.phase_uniformComplexity (A.map ι) (fun i ↦ geometric (B i))
    (geometric c) (extendVec ι v) _ (ι (r*y h)) (ι ((r-1)*y h)) ns
    (fun i ↦ ((bh i).map ι).totalDegree_le) ((ch.map ι).totalDegree_le)
  have bound := (trace k 3 3 Z ψ ((le_max_right ..).trans_lt base) odd
    (RegularTernaryCentre.phase_ground_definedOver A B c v σ (r*y h) ((r-1)*y h))
    size nt k (Algebra.ofId k (Alg k)) l).1 5 (by
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|higher
      · exact (ranks k ((le_max_right ..).trans_lt prime) M sym det B bh c ch ψ nt _ _ _ _ ns).2 par _
      · exact RegularTernaryCentre.rank_above_six odd _ _ _ _ _ _ _ ns ψ _ _ higher)
  have sign : ‖(quadraticChar k σ:ℂ)‖=1 := by
    rcases quadraticChar_dichotomy den with h|h <;> rw [h] <;> norm_num
  have gauss : ‖∑ x : Vec k m,ψ (quad M x)‖=residueSize k^((m:ℝ)/2) := by
    simpa only [phaseSum,Set.mem_univ,ite_true,one_mul,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] using
      nonsingularScaledQuadratic_norm ψ nt odd M sym ((Matrix.isUnit_iff_isUnit_det M).mpr det.isUnit) 1 one_ne_zero 0
  rw [largeTernary_regularPairTrace ψ nt odd hom M sym det B c model h w a b den]
  simp only [norm_mul,AddChar.norm_apply,one_mul,norm_pow,show ‖(quadraticChar k (a+b):ℂ)‖=1 from sign,one_pow,gauss]
  have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg qp.le _)).trans_eq ?_
  rw [show ((m:ℝ)+5)/2=(m:ℝ)/2+5/2 by ring,Real.rpow_add qp]
  push_cast
  ring

/-- The original nonopposite scalar test for a regular normal centre. -/
@[expose] def largeTernaryRegularScalars {k : Type} [Field k] {n : ℕ} (y : Vec k n → k)
    (h x : Vec k n) (a b : k) : Prop := a*b*(a+b)≠0 ∧ y (x+(b/(a+b)) • h)≠0

/-- At odd width at least nine the whole regular-centre scalar average fits
one ambient row. Its size and the characteristic threshold precede F. -/
theorem largeTernary_oddRegularRows (m : ℕ) (hm : 9 ≤ m) (par : Odd m)
    (regular : Claim.regularTernaryCentre referenceEtale := RegularTernaryCentre.referenceEtale_regularTernaryCentre) :
    ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (F : Poly k (m+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k m), M.IsSymm → M.det≠0 → ∀ (B : Fin m → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (c : Poly k 3), c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      let y := fun z : Vec k (m+3) ↦ back (m:=m) z 0
      fitsFifth (fun z ↦ scalarPiece ψ F {x | y x≠0} (largeTernaryRegularScalars y)
        (front z) (back z)) C ((m+3)+(m+3)+1) := by
  obtain ⟨C,p,fixed⟩ := largeTernary_oddFixedPairBound m par regular
  refine ⟨C,p,?_⟩
  intro k _ _ _ _ prime ψ nt F hom M sym det B bh c ch model y
  let n := m+3
  let β := ((m:ℝ)+5)/2
  let row : ℝ × ℕ := (β,0)
  let U : Chart (Alg k) (n+n) := ⟨[],[]⟩
  refine ⟨[row],by simp,?_,fun _ ↦ Set.univ,?_,?_⟩
  · intro x hx
    obtain rfl : x=row := by simpa using hx
    have wide : (9:ℝ) ≤ m := by exact_mod_cast hm
    dsimp [row,β]
    push_cast
    linarith
  · intro x hx
    obtain rfl : x=row := by simpa using hx
    exact ⟨⟨by omega,[U],by simp,by simp [U,Chart.bounded],by simp [U,Chart.carrier]⟩,
      Or.inr ⟨Nat.zero_le _,by simp [row,affineDim_univ]⟩⟩
  · intro z
    refine ⟨row,by simp,Set.mem_univ _,?_⟩
    let h := front (n:=n) z
    let w := back (m:=n) z
    let q := residueSize k
    let Y := (C:ℝ)*q^β
    let T (a b : k) := phaseSum ψ {x | appendMask {x | y x≠0} h x ∧ largeTernaryRegularScalars y h x a b}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
    have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    have estimate (a b : k) : ‖T a b‖≤Y := by
      by_cases live : a*b*(a+b)≠0
      · have eq : {x | appendMask {x | y x≠0} h x ∧ largeTernaryRegularScalars y h x a b} =
            {x | appendMask {x | y x≠0} h x ∧ y (x+(b/(a+b)) • h)≠0} :=
          Set.ext fun _ ↦ and_congr_right fun _ ↦ and_iff_right live
        dsimp only [T]
        rw [eq]
        exact fixed k prime ψ nt F hom M sym det B bh c ch model h w a b (mul_ne_zero_iff.mp live).2
      · have eq : {x | appendMask {x | y x≠0} h x ∧ largeTernaryRegularScalars y h x a b} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ live hx.2.1
        dsimp only [T]
        rw [eq]
        simpa only [phaseSum,Set.mem_empty_iff_false,ite_false,sum_const_zero,norm_zero] using
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Real.rpow_nonneg qp.le β)
    change ‖(Fintype.card k:ℂ)⁻¹^2*∑ a : k,∑ b : k,T a b‖≤Y
    rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    have sumBound : ‖∑ a,∑ b,T a b‖≤q*(q*Y) := by
      apply (norm_sum_le ..).trans
      apply (sum_le_sum fun a _ ↦ (norm_sum_le ..).trans (sum_le_sum fun b _ ↦ estimate a b)).trans_eq
      simp [q,residueSize]
    exact (mul_le_mul_of_nonneg_left sumBound (sq_nonneg q⁻¹)).trans_eq (by field_simp)

end DimensionGrowth
